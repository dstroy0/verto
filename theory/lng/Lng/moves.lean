import LngText
import Lng.any

/-!
# A program moves 1:1

The first part proves that the outputs are the same. C holds each variable as a word, and Python holds it as an int. A machine gives the
values and the operators of one language, and `run` is the same control for both. A program that divides by 0 has no
value, and one with no fuel left has no value yet.

* `bin_moves`, `un_moves`, `cmp_moves`: each operator of Python on two words gives the int of the word that C gives.
* `chart_c`, `chart_python`: the operators here are the semantics of the two charts of `Lng/any.lean`.
* `meaning`: every safe program writes the same outputs in C and in Python, for each input and each count of steps.

The second part proves the text, for the code that runs.

* `one_to_one`: where `translate` gives a target, the source and the target read as one program, and it is safe.
* `back`: the way back gives the canonical text of that program, and the way there again gives the same target.
* `same_source`: two sources with one target read as one program.
* `translated_meaning`: the source and the target of each translation write the same outputs.
-/

namespace Lng.Moves

open LngProgram Lng.Ladder

/-! ## The machines -/

/-- A language's values: a constant, each operator, and the text that an output of a value has. -/
structure Machine (V : Type) where
  num : Nat → V
  bin : Bin → V → V → Option V
  un : Un → V → V
  cmp : Cmp → V → V → Bool
  zero : V → Bool
  flag : Bool → V
  shown : V → Int

/-- C on `uint32_t` (C11 6.2.5 paragraph 9, 6.5.5 and 6.5.7). -/
def cBin : Bin → Word → Word → Option Word
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x / y)
  | .rem, x, y => if y = 0 then none else some (x % y)
  | .bitand, x, y => some (x &&& y)
  | .bitor, x, y => some (x ||| y)
  | .bitxor, x, y => some (x ^^^ y)
  | .shl, x, y => if y.toNat < 32 then some (x <<< y.toNat) else none
  | .shr, x, y => if y.toNat < 32 then some (x >>> y.toNat) else none

def cUn : Un → Word → Word
  | .neg, x => -x
  | .not, x => ~~~x

def cCmp : Cmp → Word → Word → Bool
  | .lt, x, y => x.ult y
  | .le, x, y => x.ule y
  | .gt, x, y => y.ult x
  | .ge, x, y => y.ule x
  | .eq, x, y => x == y
  | .ne, x, y => x != y

def c : Machine Word where
  num := fun n => BitVec.ofNat 32 n
  bin := cBin
  un := cUn
  cmp := cCmp
  zero := fun x => x == 0
  flag := fun b => if b then 1 else 0
  shown := fun x => (x.toNat : Int)

/-- `x & 0xffffffff` of an int. -/
def masked (x : Int) : Int := Lng.python.int (Lng.python.mask x)

/-- Python on ints, with the mask where its table has one (the Python reference, sections 6.6 to 6.9). -/
def pyBin : Bin → Int → Int → Option Int
  | .add, x, y => some (masked (x + y))
  | .sub, x, y => some (masked (x - y))
  | .mul, x, y => some (masked (x * y))
  | .div, x, y => if y = 0 then none else some (Int.fdiv x y)
  | .rem, x, y => if y = 0 then none else some (Int.fmod x y)
  | .bitand, x, y => some ((x.toNat &&& y.toNat : Nat) : Int)
  | .bitor, x, y => some ((x.toNat ||| y.toNat : Nat) : Int)
  | .bitxor, x, y => some ((x.toNat ^^^ y.toNat : Nat) : Int)
  | .shl, x, y => some (masked (x * 2 ^ y.toNat))
  | .shr, x, y => some (Int.fdiv x (2 ^ y.toNat))

def pyUn : Un → Int → Int
  | .neg, x => masked (-x)
  | .not, x => masked (-x - 1)

def pyCmp : Cmp → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)

def python : Machine Int where
  num := fun n => (n : Int)
  bin := pyBin
  un := pyUn
  cmp := pyCmp
  zero := fun x => decide (x = 0)
  flag := fun b => if b then 1 else 0
  shown := fun x => x

/-! ## The run -/

/-- An output: a value, or a text. -/
inductive Output
  | value (shown : Int)
  | text (value : String)
  deriving DecidableEq

/-- How a run ends: with its outputs, with no value, or with no fuel left. -/
inductive End (V : Type)
  | ended (state : String → V) (outputs : List Output)
  | undefined
  | unfinished

def eval {V : Type} (M : Machine V) (s : String → V) : Expr → Option V
  | .var x => some (s x)
  | .num n => some (M.num n)
  | .bin op left right =>
    match eval M s left, eval M s right with
    | some x, some y => M.bin op x y
    | _, _ => none
  | .un op left => (eval M s left).map (M.un op)

def holds {V : Type} (M : Machine V) (s : String → V) : Cond → Option Bool
  | .cmp op left right =>
    match eval M s left, eval M s right with
    | some x, some y => some (M.cmp op x y)
    | _, _ => none
  | .unless left => (eval M s left).map M.zero

def put {V : Type} (s : String → V) (x : String) (v : V) : String → V := fun y => if y = x then v else s y

/-- `first`, and then `next` from the state that it leaves. -/
def andThen {V : Type} (first : End V) (next : (String → V) → List Output → End V) : End V :=
  match first with
  | .ended s o => next s o
  | .undefined => .undefined
  | .unfinished => .unfinished

/-- The run of a program from the state `s` after the outputs `o`. Each statement takes one unit of fuel. -/
def run {V : Type} (M : Machine V) : Nat → Program → (String → V) → List Output → End V
  | 0, _, _, _ => .unfinished
  | _ + 1, .done, s, o => .ended s o
  | fuel + 1, .set x e rest, s, o =>
    match eval M s e with
    | some v => run M fuel rest (put s x v) o
    | none => .undefined
  | fuel + 1, .flag x t rest, s, o =>
    match holds M s t with
    | some b => run M fuel rest (put s x (M.flag b)) o
    | none => .undefined
  | fuel + 1, .update op x e rest, s, o =>
    match eval M s e with
    | some v =>
      match M.bin op (s x) v with
      | some w => run M fuel rest (put s x w) o
      | none => .undefined
    | none => .undefined
  | fuel + 1, .out e rest, s, o =>
    match eval M s e with
    | some v => run M fuel rest s (o ++ [.value (M.shown v)])
    | none => .undefined
  | fuel + 1, .text t rest, s, o => run M fuel rest s (o ++ [.text t])
  | fuel + 1, .branch t yes no rest, s, o =>
    match holds M s t with
    | some b => andThen (run M fuel (if b then yes else no) s o) (run M fuel rest)
    | none => .undefined
  | fuel + 1, .loop t body rest, s, o =>
    match holds M s t with
    | some true => andThen (run M fuel body s o) (run M fuel (.loop t body rest))
    | some false => run M fuel rest s o
    | none => .undefined

/-! ## Each operator moves -/

abbrev int := Lng.python.int

theorem int_inj (x y : Word) : int x = int y ↔ x = y := by
  unfold int Lng.python.int
  rw [Int.natCast_inj, BitVec.toNat_inj]

theorem int_zero (y : Word) : int y = 0 ↔ y = 0 := by
  rw [← int_inj]; rfl

theorem bin_moves (op : Bin) (x y : Word) (h : (op = .shl ∨ op = .shr) → y.toNat < 32) :
    pyBin op (int x) (int y) = (cBin op x y).map int := by
  cases op
  case add => exact congrArg (fun w => some (int w)) (Lng.python.add x y)
  case sub => exact congrArg (fun w => some (int w)) (Lng.python.sub x y)
  case mul => exact congrArg (fun w => some (int w)) (Lng.python.mul x y)
  case div =>
    by_cases hy : y = 0
    · simp [pyBin, cBin, hy, int, Lng.python.int]
    · have hi : ¬ int y = 0 := fun h => hy ((int_zero y).mp h)
      simp only [pyBin, cBin, hy, hi, ite_false, Option.map_some]
      unfold int Lng.python.int
      rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_udiv]
  case rem =>
    by_cases hy : y = 0
    · simp [pyBin, cBin, hy, int, Lng.python.int]
    · have hi : ¬ int y = 0 := fun h => hy ((int_zero y).mp h)
      simp only [pyBin, cBin, hy, hi, ite_false, Option.map_some]
      unfold int Lng.python.int
      rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_emod, BitVec.toNat_umod]
  case bitand => simp [pyBin, cBin, int, Lng.python.int]
  case bitor => simp [pyBin, cBin, int, Lng.python.int]
  case bitxor => simp [pyBin, cBin, int, Lng.python.int]
  case shl =>
    have hc := h (Or.inl rfl)
    have hp := (Lng.python.shl x y hc).trans (Lng.c.shl x y hc).symm
    simp only [pyBin, cBin, hc, ite_true, Option.map_some]
    exact congrArg (fun w => some (int w)) hp
  case shr =>
    have hc := h (Or.inr rfl)
    simp only [pyBin, cBin, hc, ite_true, Option.map_some]
    unfold int Lng.python.int
    have hp : (2 : Int) ^ ((y.toNat : Int)).toNat = ((2 ^ y.toNat : Nat) : Int) := by simp
    rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]

theorem un_moves (op : Un) (x : Word) : pyUn op (int x) = int (cUn op x) := by
  cases op
  · exact congrArg int (Lng.python.neg x)
  · exact congrArg int (Lng.python.not x)

theorem cmp_moves (op : Cmp) (x y : Word) : pyCmp op (int x) (int y) = cCmp op x y := by
  cases op
  case lt => simp [pyCmp, cCmp, int, Lng.python.int, BitVec.ult]
  case le => simp [pyCmp, cCmp, int, Lng.python.int, BitVec.ule]
  case gt => simp [pyCmp, cCmp, int, Lng.python.int, BitVec.ult]
  case ge => simp [pyCmp, cCmp, int, Lng.python.int, BitVec.ule]
  case eq =>
    by_cases h : x = y
    · simp [pyCmp, cCmp, h]
    · have hi : ¬ int x = int y := fun e => h ((int_inj x y).mp e)
      simp [pyCmp, cCmp, h, hi]
  case ne =>
    by_cases h : x = y
    · simp [pyCmp, cCmp, h]
    · have hi : ¬ int x = int y := fun e => h ((int_inj x y).mp e)
      simp [pyCmp, cCmp, h, hi]

theorem zero_moves (x : Word) : python.zero (int x) = c.zero x := by
  by_cases h : x = 0
  · simp [python, c, h, int, Lng.python.int]
  · have hi : ¬ int x = 0 := fun e => h ((int_zero x).mp e)
    simp only [python, c, hi, decide_false]
    exact (beq_eq_false_iff_ne.mpr h).symm

/-! The operators here are those of the two charts. -/

theorem chart_c (op : Bin) (x y : Word) (h : (op = .shl ∨ op = .shr) → y.toNat < 32) :
    Lng.Any.c.sem op.word x y = cBin op x y := by
  cases op <;> first | rfl | (have hc := h (by simp); simp [cBin, hc]; rfl)

theorem chart_python (op : Bin) (x y : Word) (h : (op = .shl ∨ op = .shr) → y.toNat < 32) :
    (Lng.Any.python.sem op.word x y).map int = pyBin op (int x) (int y) := by
  have hm : op.word ∈ Lng.Any.shared := by cases op <;> decide
  have hd : Lng.Any.domain op.word y := by
    intro hs
    apply h
    cases op <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs (by decide)
  rw [bin_moves op x y h, ← chart_c op x y h, Lng.Any.lift Lng.Any.c Lng.Any.python _ _ hm hm rfl x y hd hd]

/-! ## Each safe program moves -/

/-- The state of Python that holds the ints of a state of C. -/
def ints (s : String → Word) : String → Int := fun x => int (s x)

theorem ints_put (s : String → Word) (x : String) (v : Word) : put (ints s) x (int v) = ints (put s x v) := by
  funext y
  by_cases h : y = x <;> simp [put, ints, h]

theorem num_moves (n : Nat) (h : n < 4294967296) : python.num n = int (c.num n) := by
  show (n : Int) = ((BitVec.ofNat 32 n).toNat : Int)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem below_moves (s : String → Word) :
    ∀ (e : Expr), below e = true → ∀ v, eval c s e = some v → v.toNat < 32 := by
  intro e
  induction e with
  | var x => intro h; simp [below] at h
  | num n =>
    intro h v hv
    simp only [below, decide_eq_true_eq] at h
    simp only [eval, Option.some.injEq] at hv
    subst hv
    show (BitVec.ofNat 32 n).toNat < 32
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  | un op e _ => intro h; simp [below] at h
  | bin op left right ihl ihr =>
    intro h v hv
    simp only [eval] at hv
    split at hv
    · rename_i x y hx hy
      have both_left (n : Nat) (hr : right = .num n) (hn : n < 32) : op = .bitand → v.toNat < 32 := by
        intro ho
        subst ho; subst hr
        simp only [eval, Option.some.injEq] at hy
        simp only [c, cBin, Option.some.injEq] at hv
        subst hv
        rw [BitVec.toNat_and]
        refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
        rw [← hy]
        show (BitVec.ofNat 32 n).toNat < 32
        rw [BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn
      have both_right (n : Nat) (hl : left = .num n) (hn : n < 32) : op = .bitand → v.toNat < 32 := by
        intro ho
        subst ho; subst hl
        simp only [eval, Option.some.injEq] at hx
        simp only [c, cBin, Option.some.injEq] at hv
        subst hv
        rw [BitVec.toNat_and]
        refine Nat.lt_of_le_of_lt Nat.and_le_left ?_
        rw [← hx]
        show (BitVec.ofNat 32 n).toNat < 32
        rw [BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn
      have from_left (ho : op = .bitand) (hb : below left = true) : v.toNat < 32 := by
        subst ho
        simp only [c, cBin, Option.some.injEq] at hv
        subst hv
        rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_left (ihl hb x hx)
      have from_right (ho : op = .bitand) (hb : below right = true) : v.toNat < 32 := by
        subst ho
        simp only [c, cBin, Option.some.injEq] at hv
        subst hv
        rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (ihr hb y hy)
      unfold below at h
      split at h
      · simp_all
      · rename_i l n heq
        injection heq with h1 h2 h3
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact both_left n h3 h h1
        · exact from_left h1 (h2 ▸ h)
      · rename_i n r _ heq
        injection heq with h1 h2 h3
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact both_right n h2 h h1
        · exact from_right h1 (h3 ▸ h)
      · rename_i l n heq
        injection heq with h1 h2 h3
        subst h1; subst h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [eval, Option.some.injEq] at hy
        simp only [c, cBin] at hv
        split at hv
        · simp at hv
        · simp only [Option.some.injEq] at hv
          subst hv
          have hyn : y.toNat = n := by
            rw [← hy]
            show (BitVec.ofNat 32 n).toNat = n
            rw [BitVec.toNat_ofNat]
            omega
          rw [BitVec.toNat_umod, hyn]
          exact Nat.lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2
      · simp at h
    · simp at hv

theorem eval_moves (s : String → Word) :
    ∀ (e : Expr), e.safe = true → eval python (ints s) e = (eval c s e).map int := by
  intro e
  induction e with
  | var x => intro _; rfl
  | num n =>
    intro h
    simp only [Expr.safe, decide_eq_true_eq] at h
    exact congrArg some (num_moves n h)
  | un op e ih =>
    intro h
    simp only [Expr.safe] at h
    simp only [eval, ih h]
    cases eval c s e with
    | none => rfl
    | some v => exact congrArg some (un_moves op v)
  | bin op left right ihl ihr =>
    intro h
    simp only [Expr.safe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at h
    obtain ⟨⟨hl, hr⟩, hs⟩ := h
    simp only [eval, ihl hl, ihr hr]
    cases hx : eval c s left with
    | none => rfl
    | some x =>
      cases hy : eval c s right with
      | none => rfl
      | some y =>
        refine bin_moves op x y (fun ho => ?_)
        rcases hs with ⟨h1, h2⟩ | hb
        · rcases ho with ho | ho
          · exact absurd ho h1
          · exact absurd ho h2
        · exact below_moves s right hb y hy

theorem holds_moves (s : String → Word) (t : Cond) (h : t.safe = true) : holds python (ints s) t = holds c s t := by
  cases t with
  | cmp op left right =>
    simp only [Cond.safe, Bool.and_eq_true] at h
    simp only [holds, eval_moves s left h.1, eval_moves s right h.2]
    cases eval c s left with
    | none => rfl
    | some x =>
      cases eval c s right with
      | none => rfl
      | some y => exact congrArg some (cmp_moves op x y)
  | «unless» left =>
    simp only [Cond.safe] at h
    simp only [holds, eval_moves s left h]
    cases eval c s left with
    | none => rfl
    | some x => exact congrArg some (zero_moves x)

/-- The end of a run of C, as Python holds it. -/
def endInts : End Word → End Int
  | .ended s o => .ended (ints s) o
  | .undefined => .undefined
  | .unfinished => .unfinished

theorem flag_moves (b : Bool) : Machine.flag python b = int (Machine.flag c b) := by cases b <;> rfl

theorem meaning : ∀ (fuel : Nat) (p : Program) (s : String → Word) (o : List Output), p.safe = true →
    run python fuel p (ints s) o = endInts (run c fuel p s o) := by
  intro fuel
  induction fuel with
  | zero => intro p s o _; cases p <;> rfl
  | succ fuel ih =>
    intro p s o h
    cases p with
    | done => rfl
    | set x e rest =>
      simp only [Program.safe, Bool.and_eq_true] at h
      simp only [run, eval_moves s e h.1]
      cases eval c s e with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        rw [ints_put]
        exact ih rest _ o h.2
    | flag x t rest =>
      simp only [Program.safe, Bool.and_eq_true] at h
      simp only [run, holds_moves s t h.1]
      cases holds c s t with
      | none => rfl
      | some b =>
        simp only []
        rw [flag_moves, ints_put]
        exact ih rest _ o h.2
    | update op x e rest =>
      simp only [Program.safe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at h
      obtain ⟨⟨he, hs⟩, hr⟩ := h
      simp only [run, eval_moves s e he]
      cases hv : eval c s e with
      | none => rfl
      | some v =>
        have hb : python.bin op (ints s x) (int v) = (c.bin op (s x) v).map int := by
          refine bin_moves op (s x) v (fun ho => ?_)
          rcases hs with ⟨h1, h2⟩ | hb
          · rcases ho with ho | ho
            · exact absurd ho h1
            · exact absurd ho h2
          · exact below_moves s e hb v hv
        simp only [Option.map_some, hb]
        cases c.bin op (s x) v with
        | none => rfl
        | some w =>
          simp only [Option.map_some]
          rw [ints_put]
          exact ih rest _ o hr
    | out e rest =>
      simp only [Program.safe, Bool.and_eq_true] at h
      simp only [run, eval_moves s e h.1]
      cases eval c s e with
      | none => rfl
      | some v => exact ih rest s _ h.2
    | text t rest =>
      simp only [Program.safe] at h
      exact ih rest s _ h
    | branch t yes no rest =>
      simp only [Program.safe, Bool.and_eq_true] at h
      obtain ⟨⟨⟨ht, hy⟩, hn⟩, hr⟩ := h
      simp only [run, holds_moves s t ht]
      cases holds c s t with
      | none => rfl
      | some b =>
        have hb : (if b = true then yes else no).safe = true := by cases b <;> assumption
        simp only [ih _ s o hb]
        cases run c fuel (if b = true then yes else no) s o with
        | undefined => rfl
        | unfinished => rfl
        | ended s' o' => exact ih rest s' o' hr
    | loop t body rest =>
      have hall := h
      simp only [Program.safe, Bool.and_eq_true] at h
      obtain ⟨⟨ht, hb⟩, hr⟩ := h
      simp only [run, holds_moves s t ht]
      cases holds c s t with
      | none => rfl
      | some b =>
        cases b with
        | false => exact ih rest s o hr
        | true =>
          simp only [ih body s o hb]
          cases run c fuel body s o with
          | undefined => rfl
          | unfinished => rfl
          | ended s' o' => exact ih _ s' o' hall

/-! ## Each translation moves -/

open LngText

/-- The checks behind each translation that gives a target. -/
theorem translate_ok (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    ∃ p, read A s = .ok p ∧ t = write B p ∧ p.safe = true ∧ faults A ++ faults B = [] ∧
      refused X A B p = [] ∧ refused X B A p = [] ∧ LngText.reads B (write B p) p = true ∧ LngText.reads A (write A p) p = true := by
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
          rw [List.append_eq_nil_iff] at hr
          exact ⟨p, hp, h.symm, hc.1.1, hf, hr.1, hr.2, hc.1.2, hc.2⟩
        · simp at h
      · simp at h
  · simp at h

theorem reads_ok (L : Language) (t : String) (p : Program) (h : LngText.reads L t p = true) : read L t = .ok p := by
  unfold LngText.reads at h
  split at h
  · rename_i q hq
    rw [hq, of_decide_eq_true h]
  · simp at h

theorem one_to_one (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    ∃ p, read A s = .ok p ∧ read B t = .ok p ∧ p.safe = true := by
  obtain ⟨p, hs, ht, hsafe, _, _, _, hb, _⟩ := translate_ok X A B s t h
  exact ⟨p, hs, ht ▸ reads_ok B _ p hb, hsafe⟩

theorem back (X : List LngLift.Crossing) (A B : Language) (s t : String) (h : translate X A B s = .ok t) :
    ∃ canonical, translate X B A t = .ok canonical ∧ translate X A B canonical = .ok t := by
  obtain ⟨p, _, ht, hsafe, hf, h1, h2, hb, ha⟩ := translate_ok X A B s t h
  have hf' : faults B ++ faults A = [] := by
    rw [List.append_eq_nil_iff] at hf ⊢
    exact ⟨hf.2, hf.1⟩
  refine ⟨write A p, ?_, ?_⟩
  · subst ht
    unfold translate
    simp [hf', reads_ok B _ p hb, h1, h2, hsafe, ha, hb]
  · subst ht
    unfold translate
    simp [hf, reads_ok A _ p ha, h1, h2, hsafe, ha, hb]

theorem same_source (X : List LngLift.Crossing) (A B : Language) (s s' t : String)
    (h : translate X A B s = .ok t) (h' : translate X A B s' = .ok t) : read A s = read A s' := by
  obtain ⟨p, hs, ht, _⟩ := one_to_one X A B s t h
  obtain ⟨q, hs', ht', _⟩ := one_to_one X A B s' t h'
  rw [ht] at ht'
  injection ht' with hpq
  rw [hs, hs', hpq]

theorem translated_meaning (X : List LngLift.Crossing) (A B : Language) (source t : String)
    (h : translate X A B source = .ok t) :
    ∃ p, read A source = .ok p ∧ read B t = .ok p ∧ ∀ (fuel : Nat) (s : String → Word),
      run python fuel p (ints s) [] = endInts (run c fuel p s []) := by
  obtain ⟨p, hs, ht, hsafe⟩ := one_to_one X A B source t h
  exact ⟨p, hs, ht, fun fuel s => meaning fuel p s [] hsafe⟩

end Lng.Moves
