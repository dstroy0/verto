import Lng.g_lng
import Lng.matrix
import Lng.charts
import Lng.dirty_rows

/-!
# The three sets of mnemonics map onto each other

The three sets are the words of `.g`, the mnemonics of the branch pair and the words of the transpiler. Each word here
is a row of a table that harness.py lng prove writes.

The words of `.g` are a matrix, the types by the core ops:

* `cell_there`: each cell goes to two words of the transpiler, a thing and an operation on it.
* `cell_injective`: no two cells go to the same two words.

A transition with a bit on each side does one of two things to a side. A word of `.g` does each of them, and so does a
word of the transpiler:

* `transpiler_once` and `g_once`: from each state to each state, exactly one pair of words goes there.
* `gsm_there`: the pair of each row of gsm goes from the state that the row leaves to the state that it reaches.
* `gsm_onto`: each of the 16 transitions is a row of the state-transition matrix, exactly once.
* `g_onto`: the pairs of `.g` go onto the pairs of the transpiler, none twice.
* `around`: gsm to `.g` to the transpiler gives the same words as gsm to the transpiler.

A state with no bit has no words here, and its transitions stay out of these theorems.

* `compounds_law`: each part of a compound is a word of the transpiler, and the parts are the compound.
* `bridges_law`: each bridge word of a chart is a word of the transpiler or a compound.
* `flavors_law`: each key of a flavor is a compound.
-/

namespace Lng.Aligned

open Lng.GRows Lng.g Lng.Charts

/-- The words of the transpiler for every file. -/
def words : List String := (crossings.filter (·.target == "")).map (·.word)

-- ---- the matrix of .g ----

/-- The rows of the matrix: each exact type. -/
def types : List HolRow := holRows.filter (fun r => r.type == "type" && r.transpiler != "")

/-- The columns of the matrix: each core op, and the plain `=`. -/
def ops : List HolRow := holRows.filter (fun r => r.type == "core op" || r.word == "equals")

/-- The two words of a cell: the thing, and the operation on it. -/
def cell (t o : HolRow) : String × String := (bridge t, bridge o)

set_option maxRecDepth 20000 in
theorem cell_there : (types.all (fun t => words.contains (bridge t)) && ops.all (fun o => words.contains (bridge o))) = true := by
  decide

theorem types_once : (types.map bridge).Nodup := by decide

set_option maxRecDepth 20000 in
theorem ops_once : (ops.map bridge).Nodup := by decide

theorem same_of_nodup {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, ha, _, _, _ => by simp at ha
  | c :: rest, hn, a, ha, b, hb, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with one | one <;> rcases List.mem_cons.mp hb with two | two
    · rw [one, two]
    · exact absurd (List.mem_map.mpr ⟨b, two, by rw [← h, one]⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨a, one, by rw [h, two]⟩) hn.1
    · exact same_of_nodup f rest hn.2 a one b two h

theorem cell_injective (t t' o o' : HolRow) (ht : t ∈ types) (ht' : t' ∈ types) (ho : o ∈ ops) (ho' : o' ∈ ops)
    (h : cell t o = cell t' o') : t = t' ∧ o = o' :=
  ⟨same_of_nodup bridge types types_once t ht t' ht' (congrArg Prod.fst h),
   same_of_nodup bridge ops ops_once o ho o' ho' (congrArg Prod.snd h)⟩

-- ---- the transitions ----

/-- The two bits of a state. -/
abbrev State := String × String

def states : List State := [("1", "0"), ("0", "1"), ("1", "1"), ("0", "0")]

/-- The anchor of a word of the transpiler. -/
def wordAnchor (w : String) : Option String := anchors.lookup w

/-- The word of the transpiler that a word of `.g` crosses to. -/
def crossed (w : String) : Option String := (holRows.find? (·.word == w)).map bridge

/-- The two anchors of a side: the bit stays, or it turns. -/
def sideAnchors : List String := ["copy", "invert"]

/-- Each word of the transpiler with the anchor of a side. -/
def transpilerSides : List String := (anchors.filter (fun p => sideAnchors.contains p.2)).map (·.1)

/-- Each word of `.g` that crosses to one of them. -/
def gSides : List String := (ops.filter (fun o => transpilerSides.contains (bridge o))).map (·.word)

def pairs (l : List String) : List (String × String) := l.flatMap (fun a => l.map (fun b => (a, b)))

/-- The pair of `.g` as a pair of the transpiler. -/
def cross (p : String × String) : Option (String × String) :=
  (crossed p.1).bind (fun a => (crossed p.2).map (fun b => (a, b)))

/-- The state that a pair of words of the transpiler reaches from `from_`. -/
def reach (from_ : State) (p : String × String) : Option State :=
  (wordAnchor p.1).bind (fun a => (wordAnchor p.2).map (fun b => (Matrix.apply a from_.1, Matrix.apply b from_.2)))

/-- The pairs of the transpiler that go from `p` to `q`. -/
def toTranspiler (p q : State) : List (String × String) := (pairs transpilerSides).filter (fun w => reach p w == some q)

/-- The pairs of `.g` that go from `p` to `q`. -/
def toG (p q : State) : List (String × String) := (pairs gSides).filter (fun w => (cross w).bind (reach p) == some q)

/-- The rows of gsm that are a transition with a bit on each side. -/
def moved : List MatrixRows.Row := MatrixRows.rows.filter (fun r => !Matrix.branch r && r.left != "-" && r.right != "-")

theorem transpiler_once : states.all (fun p => states.all (fun q => (toTranspiler p q).length == 1)) = true := by decide

set_option maxRecDepth 20000 in
theorem g_once : states.all (fun p => states.all (fun q => (toG p q).length == 1)) = true := by decide

set_option maxRecDepth 20000 in
theorem gsm_there : moved.all (fun r =>
    (toTranspiler (r.pastLeft, r.pastRight) (r.presentLeft, r.presentRight)).map
      (fun w => (wordAnchor w.1, wordAnchor w.2)) ==
    [(some (Matrix.anchorOf r.left), some (Matrix.anchorOf r.right))]) = true := by decide

set_option maxRecDepth 20000 in
theorem gsm_onto : states.all (fun p => states.all (fun q =>
    (moved.filter (fun r => r.table == "the state-transition matrix" &&
      (r.pastLeft, r.pastRight) == p && (r.presentLeft, r.presentRight) == q)).length == 1)) = true := by decide

theorem g_onto : (pairs gSides).filterMap cross = pairs transpilerSides ∧ (pairs gSides).Nodup ∧ (pairs transpilerSides).Nodup := by
  decide

set_option maxRecDepth 20000 in
theorem around : states.all (fun p => states.all (fun q => (toG p q).filterMap cross == toTranspiler p q)) = true := by decide

-- ---- the compounds ----

set_option maxRecDepth 20000 in
theorem compounds_law : (compounds.all (fun c => decide (2 ≤ c.2.length) && "_".intercalate c.2 == c.1 &&
    c.2.all (fun part => words.contains part) && !words.contains c.1)) = true ∧ (compounds.map (·.1)).Nodup := by decide

set_option maxRecDepth 20000 in
theorem bridges_law : charts.all (fun r => words.contains r.bridge || (compounds.map (·.1)).contains r.bridge) = true := by decide

theorem flavors_law : DirtyRows.keys.all (fun k => (compounds.map (·.1)).contains k) = true := by decide

end Lng.Aligned
