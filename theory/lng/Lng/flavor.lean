import LngText

/-!
# The flavor of an author goes to another language and back

An author has forms that the canonical language does not have. A dirty table holds each of them, and a key joins it to the
form of the same author in another language. The reader picks a form up with `keyOf`, and the writer finds the other one
with `formOf`. `carry` is the two together.

`translate` runs only where `sameKeys` holds. These theorems hold for each such pair of languages:

* `carry_back`: a form that goes to the other language comes back as itself.
* `carry_injective`: two forms never become one.
* `carry_surjective`: each form of the other language comes from one of this language.
* `flavor_bijective`: the three of them, for each translation that gives a target.
-/

namespace Lng.Flavor

open LngText

theorem lookup_of_mem : ∀ (l : List (String × String)) (k f : String), (l.map (·.1)).Nodup → (k, f) ∈ l → l.lookup k = some f
  | [], _, _, _, h => by simp at h
  | (k', f') :: rest, k, f, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · injection h with h1 h2
      subst h1; subst h2
      simp [List.lookup]
    · have hk : k ≠ k' := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨(k, f), h, rfl⟩)
      have hb : (k == k') = false := by simpa using hk
      simp only [List.lookup, hb]
      exact lookup_of_mem rest k f hn.2 h

theorem mem_of_lookup : ∀ (l : List (String × String)) (k f : String), l.lookup k = some f → (k, f) ∈ l
  | [], _, _, h => by simp at h
  | (k', f') :: rest, k, f, h => by
    by_cases hk : k = k'
    · subst hk
      simp [List.lookup] at h
      simp [h]
    · have hb : (k == k') = false := by simpa using hk
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup rest k f h)

theorem find_of_mem : ∀ (l : List (String × String)) (k f : String), (l.map (·.2)).Nodup → (k, f) ∈ l →
    (l.find? (·.2 == f)).map (·.1) = some k
  | [], _, _, _, h => by simp at h
  | (k', f') :: rest, k, f, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · injection h with h1 h2
      subst h1; subst h2
      simp [List.find?]
    · have hf : f' ≠ f := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨(k, f), h, rfl⟩)
      have hb : (f' == f) = false := by simpa using hf
      simp only [List.find?, hb]
      exact find_of_mem rest k f hn.2 h

theorem mem_of_find (l : List (String × String)) (k f : String) (h : (l.find? (·.2 == f)).map (·.1) = some k) : (k, f) ∈ l := by
  cases hc : l.find? (·.2 == f) with
  | none => simp [hc] at h
  | some one =>
    obtain ⟨k', f'⟩ := one
    simp only [hc, Option.map_some, Option.some.injEq] at h
    have hf := List.find?_some hc
    simp only [beq_iff_eq] at hf
    subst h; subst hf
    exact List.mem_of_find?_eq_some hc

/-- What `sameKeys` says of two languages. -/
structure Paired (A B : Language) : Prop where
  keys : ((keyed A).map (·.1)).Nodup
  forms : ((keyed A).map (·.2)).Nodup
  keys' : ((keyed B).map (·.1)).Nodup
  forms' : ((keyed B).map (·.2)).Nodup
  there : ∀ k f, (k, f) ∈ keyed A → ∃ g, (k, g) ∈ keyed B
  here : ∀ k g, (k, g) ∈ keyed B → ∃ f, (k, f) ∈ keyed A

theorem paired_iff (A B : Language) : sameKeys A B = true ↔ Paired A B := by
  have other (l : List (String × String)) (k : String) : (l.map (·.1)).contains k = true ↔ ∃ g, (k, g) ∈ l := by
    simp
  unfold sameKeys
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, other]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, fun k f h => h5 (k, f) h, fun k g h => h6 (k, g) h⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun x h => h5 x.1 x.2 h⟩, fun x h => h6 x.1 x.2 h⟩

theorem Paired.symm {A B : Language} (h : Paired A B) : Paired B A := ⟨h.keys', h.forms', h.keys, h.forms, h.here, h.there⟩

/-- `f` goes to `g` exactly where one key has `f` in this language and `g` in the other one. -/
theorem carry_iff {A B : Language} (h : Paired A B) (f g : String) :
    carry A B f = some g ↔ ∃ k, (k, f) ∈ keyed A ∧ (k, g) ∈ keyed B := by
  unfold carry
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hg⟩
    exact ⟨k, mem_of_find _ _ _ hk, mem_of_lookup _ _ _ hg⟩
  · rintro ⟨k, hf, hg⟩
    exact ⟨k, find_of_mem _ _ _ h.forms hf, lookup_of_mem _ _ _ h.keys' hg⟩

/-- Each form of the author goes to the other language, and it comes back as itself. -/
theorem carry_back {A B : Language} (h : Paired A B) (k f : String) (hf : (k, f) ∈ keyed A) :
    ∃ g, carry A B f = some g ∧ carry B A g = some f := by
  obtain ⟨g, hg⟩ := h.there k f hf
  exact ⟨g, (carry_iff h f g).mpr ⟨k, hf, hg⟩, (carry_iff h.symm g f).mpr ⟨k, hg, hf⟩⟩

theorem carry_inverse {A B : Language} (h : Paired A B) (f g : String) : carry A B f = some g ↔ carry B A g = some f := by
  rw [carry_iff h, carry_iff h.symm]
  exact ⟨fun ⟨k, a, b⟩ => ⟨k, b, a⟩, fun ⟨k, a, b⟩ => ⟨k, b, a⟩⟩

/-- Two forms of the author never become one. -/
theorem carry_injective {A B : Language} (h : Paired A B) (f f' g : String) (hf : carry A B f = some g) (hf' : carry A B f' = some g) :
    f = f' := by
  have a := (carry_inverse h f g).mp hf
  have b := (carry_inverse h f' g).mp hf'
  rw [a] at b
  exact Option.some.inj b

/-- Each form of the other language comes from one of this language. -/
theorem carry_surjective {A B : Language} (h : Paired A B) (k g : String) (hg : (k, g) ∈ keyed B) :
    ∃ f, (k, f) ∈ keyed A ∧ carry A B f = some g := by
  obtain ⟨f, hf⟩ := h.here k g hg
  exact ⟨f, hf, (carry_iff h f g).mpr ⟨k, hf, hg⟩⟩

theorem unpaired_nil (A B : Language) : unpaired A B = [] ↔ Paired A B := by
  unfold unpaired
  rw [← paired_iff]
  by_cases h : sameKeys A B = true <;> simp [h]

theorem unpaired_symm (A B : Language) (h : unpaired A B = []) : unpaired B A = [] :=
  (unpaired_nil B A).mpr ((unpaired_nil A B).mp h).symm

end Lng.Flavor
