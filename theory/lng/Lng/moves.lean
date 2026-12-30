import LngText
import Lng.flavor
import Lng.meaning

/-!
# A source moves 1:1

These theorems hold for the code that runs, `LngText.translate`, and for each source that it gives a target. The
translation reads its own target back, and it gives none where the two programs differ.

* `one_to_one`: the source and the target read as one program, and it is safe.
* `back`: the way back gives the canonical text of that program, and the way there again gives the same target.
* `same_source`: two sources with one target read as one program.
* `flavor_bijective`: the forms of an author in the two languages are one to one, and the program keeps the key of each
  (`Lng/flavor.lean`).
* `translated_outputs`: the program ends the same way in C and in Python, with the same outputs
  (`Lng/meaning.lean`).
-/

namespace Lng.Moves

open LngProgram LngText

/-- The checks behind each translation that gives a target. -/
theorem translate_ok (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    ∃ p, read A s = .ok p ∧ t = write B p ∧ p.safe = true ∧ faults A ++ faults B ++ repeats A ++ repeats B ++ unpaired A B = [] ∧
      unordered (leftFirst A B) p ++ whole p ++ refused X A B p ++ refused X B A p = [] ∧ reads B (write B p) p = true ∧ reads A (write A p) p = true := by
  unfold translate at h
  split at h
  · rename_i hf
    split at h
    · simp at h
    · rename_i p hp
      split at h
      · rename_i hr
        split at h
        · rename_i hc
          injection h with h
          simp only [Bool.and_eq_true] at hc
          exact ⟨p, hp, h.symm, hc.1.1, hf, hr, hc.1.2, hc.2⟩
        · simp at h
      · simp at h
  · simp at h

theorem reads_ok (L : Language) (t : String) (p : Source) (h : reads L t p = true) : read L t = .ok p := by
  unfold reads at h
  split at h
  · rename_i q hq
    rw [hq, of_decide_eq_true h]
  · simp at h

theorem one_to_one (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    ∃ p, read A s = .ok p ∧ read B t = .ok p ∧ p.safe = true := by
  obtain ⟨p, hs, ht, hsafe, _, _, hb, _⟩ := translate_ok X A B s t h
  exact ⟨p, hs, ht ▸ reads_ok B _ p hb, hsafe⟩

theorem back (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    ∃ canonical, translate X B A t = .ok canonical ∧ translate X A B canonical = .ok t := by
  obtain ⟨p, _, ht, hsafe, hf, hr, hb, ha⟩ := translate_ok X A B s t h
  have hf' : faults B ++ faults A ++ repeats B ++ repeats A ++ unpaired B A = [] := by
    simp only [List.append_eq_nil_iff] at hf ⊢
    exact ⟨⟨⟨⟨hf.1.1.1.2, hf.1.1.1.1⟩, hf.1.2⟩, hf.1.1.2⟩, Lng.Flavor.unpaired_symm A B hf.2⟩
  have hl : leftFirst B A = leftFirst A B := Bool.or_comm _ _
  have hr' : unordered (leftFirst B A) p ++ whole p ++ refused X B A p ++ refused X A B p = [] := by
    rw [hl]
    simp only [List.append_eq_nil_iff] at hr ⊢
    exact ⟨⟨⟨hr.1.1.1, hr.1.1.2⟩, hr.2⟩, hr.1.2⟩
  refine ⟨write A p, ?_, ?_⟩
  · subst ht
    unfold translate
    rw [hf']
    simp only [reads_ok B _ p hb, hr', hsafe, ha, hb, Bool.and_self, ite_true]
  · subst ht
    unfold translate
    rw [hf]
    simp only [reads_ok A _ p ha, hr, hsafe, ha, hb, Bool.and_self, ite_true]

theorem same_source (X : List LngLift.Crossing) (A B : Language) (s s' t : String)
    (h : translate X A B s = .ok t) (h' : translate X A B s' = .ok t) : read A s = read A s' := by
  obtain ⟨p, hs, ht, _⟩ := one_to_one X A B s t h
  obtain ⟨q, hs', ht', _⟩ := one_to_one X A B s' t h'
  rw [ht] at ht'
  injection ht' with hpq
  rw [hs, hs', hpq]

/-- Where a translation gives a target, the forms of the author in the two languages are one to one. Each goes to the other
language and comes back as itself, no two of them become one, and each form there comes from one here. -/
theorem flavor_bijective (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    (∀ k f, (k, f) ∈ keyed A → ∃ g, carry A B f = some g ∧ carry B A g = some f) ∧
      (∀ f f' g, carry A B f = some g → carry A B f' = some g → f = f') ∧
      (∀ k g, (k, g) ∈ keyed B → ∃ f, (k, f) ∈ keyed A ∧ carry A B f = some g) := by
  obtain ⟨_, _, _, _, hf, _, _, _⟩ := translate_ok X A B s t h
  simp only [List.append_eq_nil_iff] at hf
  have hp := (Lng.Flavor.unpaired_nil A B).mp hf.2
  exact ⟨Lng.Flavor.carry_back hp, Lng.Flavor.carry_injective hp, Lng.Flavor.carry_surjective hp⟩

theorem translated_outputs (X : List LngLift.Crossing) (A B : Language) (s t : String)
    (h : translate X A B s = .ok t) :
    ∃ p, read A s = .ok p ∧ read B t = .ok p ∧
      ∀ fuel, Lng.Meaning.results Lng.Meaning.python fuel p = Lng.Meaning.results Lng.Meaning.c fuel p := by
  obtain ⟨p, hs, ht, hsafe⟩ := one_to_one X A B s t h
  exact ⟨p, hs, ht, fun fuel => Lng.Meaning.same_outputs p hsafe fuel⟩

end Lng.Moves
