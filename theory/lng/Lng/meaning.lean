import LngProgram
import Lng.any
import Lng.relation

/-!
# A program has the same outputs in C and in Python

C holds each value as a word of 32 places, and its type tells how an operator reads it. Python holds each value as an
int: from 0 to 2^32 - 1 for a word, and from -2^31 to 2^31 - 1 for a signed word. A machine gives the values and the
operators of one language, and `run` is the same control for both.

A run ends with its outputs, or it has no value, or it has no fuel left. A quotient by 0 has no value.

* `word_moves`, `int_moves`: each operator of Python on two ints gives the int of the word that C gives.
* `signed_c`: each signed operator of C is the relation of its anchor, read signed (`Lng/relation.lean`).
* `chart_c`, `chart_python`: the operators with no sign are the semantics of the two charts of `Lng/any.lean`.
* `moves`: each expression and each program of a safe source moves, for each state and each count of steps.
* `same_outputs`: a safe source ends the same way in C and in Python, with the same outputs.
-/

namespace Lng.Meaning

open LngProgram Lng.Ladder

/-! ## The machines -/

/-- The values of a language, its operators, and the int that an output shows. -/
structure Machine (V : Type) where
  num : Ty → Int → V
  bin : Bin → Ty → V → V → Option V
  un : Un → Ty → V → V
  cast : Ty → V → V
  cmp : Cmp → Ty → V → V → Bool
  holds : V → Bool
  flag : Bool → V
  shown : Ty → V → Int

/-- C on `uint32_t` (C11 6.2.5 paragraph 9, 6.5.5 and 6.5.7). -/
def cWord : Bin → Word → Word → Option Word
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

/-- C on `int32_t`, in the forms of c_signed.tsv. Each of them wraps, and none leaves the values of the type. -/
def cInt : Bin → Word → Word → Option Word
  | .div, x, y => if y = 0 then none else some (x.sdiv y)
  | .rem, x, y => if y = 0 then none else some (x.srem y)
  | .shr, x, y => if y.toNat < 32 then some (x.sshiftRight y.toNat) else none
  | op, x, y => cWord op x y

def cUn : Un → Word → Word
  | .neg, x => -x
  | .not, x => ~~~x

def cCmp : Cmp → Ty → Word → Word → Bool
  | .lt, .word, x, y => x.ult y
  | .le, .word, x, y => x.ule y
  | .gt, .word, x, y => y.ult x
  | .ge, .word, x, y => y.ule x
  | .lt, .int, x, y => x.slt y
  | .le, .int, x, y => x.sle y
  | .gt, .int, x, y => y.slt x
  | .ge, .int, x, y => y.sle x
  | .eq, _, x, y => x == y
  | .ne, _, x, y => x != y

/-- The int that a word is. -/
def rep : Ty → Word → Int
  | .word, x => (x.toNat : Int)
  | .int, x => x.toInt

def c : Machine Word where
  num := fun _ n => BitVec.ofInt 32 n
  bin := fun op t => match t with | .word => cWord op | .int => cInt op
  un := fun op _ => cUn op
  cast := fun _ x => x
  cmp := cCmp
  holds := fun x => x != 0
  flag := fun b => if b then 1 else 0
  shown := rep

/-- `x & 0xffffffff` of an int. -/
def masked (x : Int) : Int := rep .word (BitVec.ofInt 32 x)

/-- `ctypes.c_int32(x).value` of an int: its low 32 places, read signed. -/
def wrapped (x : Int) : Int := rep .int (BitVec.ofInt 32 x)

/-- Python on the ints of words with no sign (the Python reference, sections 6.6 to 6.9). -/
def pyWord : Bin → Int → Int → Option Int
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

/-- Python on the ints of signed words, in the forms of python_signed.tsv. `&`, `|` and `^` read an int with its sign
repeated without end. Two ints of 32 places thus give the word operator on their words.

`int(x / y)` is the quotient cut toward 0. The double of `x / y` is off by at most 2^-22 / |y|, since both ints have 32
places. A quotient that is no whole number is at least 1 / |y| from the next one, and so the cut is exact. `math.fmod`
has no error, and it keeps the sign of the first int. -/
def pyInt : Bin → Int → Int → Option Int
  | .add, x, y => some (wrapped (x + y))
  | .sub, x, y => some (wrapped (x - y))
  | .mul, x, y => some (wrapped (x * y))
  | .div, x, y => if y = 0 then none else some (wrapped (x.tdiv y))
  | .rem, x, y => if y = 0 then none else some (x.tmod y)
  | .bitand, x, y => some (rep .int (BitVec.ofInt 32 x &&& BitVec.ofInt 32 y))
  | .bitor, x, y => some (rep .int (BitVec.ofInt 32 x ||| BitVec.ofInt 32 y))
  | .bitxor, x, y => some (rep .int (BitVec.ofInt 32 x ^^^ BitVec.ofInt 32 y))
  | .shl, x, y => some (wrapped (x * 2 ^ y.toNat))
  | .shr, x, y => some (Int.fdiv x (2 ^ y.toNat))

def pyUn : Un → Ty → Int → Int
  | .neg, .word, x => masked (-x)
  | .not, .word, x => masked (-x - 1)
  | .neg, .int, x => wrapped (-x)
  | .not, .int, x => -x - 1

def pyCmp : Cmp → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)

def python : Machine Int where
  num := fun _ n => n
  bin := fun op t => match t with | .word => pyWord op | .int => pyInt op
  un := pyUn
  cast := fun t x => match t with | .word => masked x | .int => wrapped x
  cmp := fun op _ => pyCmp op
  holds := fun x => decide (x ≠ 0)
  flag := fun b => if b then 1 else 0
  shown := fun _ x => x

/-! ## The run -/

/-- An output: a value, or a text. -/
inductive Output
  | value (shown : Int)
  | text (value : String)
  deriving DecidableEq

/-- What an expression gives: a value with the outputs after it, no value, or no fuel left. -/
inductive Got (V : Type)
  | value (v : V) (outputs : List Output)
  | undefined
  | unfinished

/-- How a program ends. -/
inductive End (V : Type)
  | ended (state : String → V) (outputs : List Output)
  | answered (v : Option V) (outputs : List Output)
  | stopped (state : String → V) (outputs : List Output)
  | turned (state : String → V) (outputs : List Output)
  | undefined
  | unfinished

def put {V : Type} (s : String → V) (x : String) (v : V) : String → V := fun y => if y = x then v else s y

/-- The state in which a function starts: each parameter with its argument, and 0 for each other name. -/
def entered {V : Type} (zero : V) : List (String × Ty) → List V → String → V
  | (x, _) :: more, v :: vs => put (entered zero more vs) x v
  | _, _ => fun _ => zero

def Got.then {V W : Type} (got : Got V) (next : V → List Output → Got W) : Got W :=
  match got with
  | .value v o => next v o
  | .undefined => .undefined
  | .unfinished => .unfinished

def Got.end {V W : Type} (got : Got V) (next : V → List Output → End W) : End W :=
  match got with
  | .value v o => next v o
  | .undefined => .undefined
  | .unfinished => .unfinished

def orUndefined {V : Type} (v : Option V) (o : List Output) : Got V :=
  match v with
  | some v => .value v o
  | none => .undefined

mutual

/-- The value of an expression in the state `s` after the outputs `o`. Each step takes one unit of fuel. -/
def eval {V : Type} (M : Machine V) (fs : List Function) : Nat → Expr → (String → V) → List Output → Got V
  | 0, _, _, _ => .unfinished
  | n + 1, e, s, o =>
    match e with
    | .var _ x => .value (s x) o
    | .num t k => .value (M.num t k) o
    | .bin op t l r => (eval M fs n l s o).then fun x o => (eval M fs n r s o).then fun y o => orUndefined (M.bin op t x y) o
    | .un op t l => (eval M fs n l s o).then fun x o => .value (M.un op t x) o
    | .cast t l => (eval M fs n l s o).then fun x o => .value (M.cast t x) o
    | .cmp op t l r => (eval M fs n l s o).then fun x o => (eval M fs n r s o).then fun y o => .value (M.flag (M.cmp op t x y)) o
    | .unless l => (eval M fs n l s o).then fun x o => .value (M.flag (!M.holds x)) o
    | .both l r => (eval M fs n l s o).then fun x o =>
      if M.holds x then (eval M fs n r s o).then fun y o => .value (M.flag (M.holds y)) o else .value (M.flag false) o
    | .either l r => (eval M fs n l s o).then fun x o =>
      if M.holds x then .value (M.flag true) o else (eval M fs n r s o).then fun y o => .value (M.flag (M.holds y)) o
    | .pick _ t a b => (eval M fs n t s o).then fun x o => if M.holds x then eval M fs n a s o else eval M fs n b s o
    | .call _ f args =>
      match called fs f with
      | none => .undefined
      | some f => (evalArgs M fs n args s o).then fun vs o =>
        match run M fs n f.body (entered (M.num .word 0) f.parameters vs) o with
        | .answered (some v) o => .value v o
        | .unfinished => .unfinished
        | _ => .undefined
    | .arg .. => .undefined
    | .none => .undefined

def evalArgs {V : Type} (M : Machine V) (fs : List Function) : Nat → Expr → (String → V) → List Output → Got (List V)
  | 0, _, _, _ => .unfinished
  | n + 1, e, s, o =>
    match e with
    | .none => .value [] o
    | .arg first rest => (eval M fs n first s o).then fun x o => (evalArgs M fs n rest s o).then fun xs o => .value (x :: xs) o
    | _ => .undefined

/-- The end of a program from the state `s` after the outputs `o`. -/
def run {V : Type} (M : Machine V) (fs : List Function) : Nat → Program → (String → V) → List Output → End V
  | 0, _, _, _ => .unfinished
  | n + 1, p, s, o =>
    match p with
    | .done => .ended s o
    | .set _ x e rest => (eval M fs n e s o).end fun v o => run M fs n rest (put s x v) o
    | .update op x e rest => (eval M fs n e s o).end fun v o =>
      match M.bin op .word (s x) v with
      | some w => run M fs n rest (put s x w) o
      | none => .undefined
    | .out e rest => (eval M fs n e s o).end fun v o => run M fs n rest s (o ++ [.value (M.shown e.type v)])
    | .text t rest => run M fs n rest s (o ++ [.text t])
    | .act f args rest =>
      match called fs f with
      | none => .undefined
      | some f => (evalArgs M fs n args s o).end fun vs o =>
        match run M fs n f.body (entered (M.num .word 0) f.parameters vs) o with
        | .answered _ o => run M fs n rest s o
        | .ended _ o => run M fs n rest s o
        | .unfinished => .unfinished
        | _ => .undefined
    | .branch t yes no rest => (eval M fs n t s o).end fun x o =>
      match run M fs n (if M.holds x then yes else no) s o with
      | .ended s o => run M fs n rest s o
      | other => other
    | .loop t body rest => (eval M fs n t s o).end fun x o =>
      if M.holds x then
        match run M fs n body s o with
        | .ended s o => run M fs n (.loop t body rest) s o
        | .turned s o => run M fs n (.loop t body rest) s o
        | .stopped s o => run M fs n rest s o
        | other => other
      else run M fs n rest s o
    | .ret e _ => (eval M fs n e s o).end fun v o => .answered (some v) o
    | .leave _ => .answered none o
    | .stop _ => .stopped s o
    | .next _ => .turned s o

end

/-! ## Each operator moves -/

theorem word_inj (x y : Word) : rep .word x = rep .word y ↔ x = y := by
  show ((x.toNat : Int) = (y.toNat : Int)) ↔ _
  rw [Int.natCast_inj, BitVec.toNat_inj]

theorem rep_inj (t : Ty) (x y : Word) : rep t x = rep t y ↔ x = y := by
  cases t
  · exact word_inj x y
  · exact BitVec.toInt_inj

theorem rep_zero (t : Ty) (x : Word) : rep t x = 0 ↔ x = 0 := by
  have h : rep t 0 = 0 := by cases t <;> rfl
  rw [← rep_inj t x 0, h]

theorem ofInt_rep (t : Ty) (x : Word) : BitVec.ofInt 32 (rep t x) = x := by
  cases t
  · show BitVec.ofInt 32 ((x.toNat : Nat) : Int) = x
    rw [BitVec.ofInt_natCast]; simp
  · exact BitVec.ofInt_toInt

theorem word_moves (op : Bin) (x y : Word) (h : op.shifts = true → y.toNat < 32) :
    pyWord op (rep .word x) (rep .word y) = (cWord op x y).map (rep .word) := by
  have hz : (rep .word y = 0) ↔ y = 0 := rep_zero .word y
  cases op
  case add => exact congrArg (fun w => some (rep .word w)) (Lng.python.add x y)
  case sub => exact congrArg (fun w => some (rep .word w)) (Lng.python.sub x y)
  case mul => exact congrArg (fun w => some (rep .word w)) (Lng.python.mul x y)
  case div =>
    by_cases hy : y = 0
    · simp [pyWord, cWord, hy, rep]
    · have hi : ¬ rep .word y = 0 := fun h => hy (hz.mp h)
      simp only [pyWord, cWord, hy, hi, ite_false, Option.map_some]
      show some (Int.fdiv (x.toNat : Int) (y.toNat : Int)) = some (((x / y).toNat : Nat) : Int)
      rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_udiv]
  case rem =>
    by_cases hy : y = 0
    · simp [pyWord, cWord, hy, rep]
    · have hi : ¬ rep .word y = 0 := fun h => hy (hz.mp h)
      simp only [pyWord, cWord, hy, hi, ite_false, Option.map_some]
      show some (Int.fmod (x.toNat : Int) (y.toNat : Int)) = some (((x % y).toNat : Nat) : Int)
      rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_emod, BitVec.toNat_umod]
  case bitand => simp [pyWord, cWord, rep]
  case bitor => simp [pyWord, cWord, rep]
  case bitxor => simp [pyWord, cWord, rep]
  case shl =>
    have hc := h rfl
    have hp := (Lng.python.shl x y hc).trans (Lng.c.shl x y hc).symm
    simp only [pyWord, cWord, hc, ite_true, Option.map_some]
    exact congrArg (fun w => some (rep .word w)) hp
  case shr =>
    have hc := h rfl
    simp only [pyWord, cWord, hc, ite_true, Option.map_some]
    show some (Int.fdiv (x.toNat : Int) (2 ^ ((y.toNat : Int)).toNat)) = some (((x >>> y.toNat).toNat : Nat) : Int)
    have hp : (2 : Int) ^ ((y.toNat : Int)).toNat = ((2 ^ y.toNat : Nat) : Int) := by simp
    rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]

theorem wrapped_eq (x : Int) : wrapped x = x.bmod (2 ^ 32) := BitVec.toInt_ofInt x

theorem count_moves (t : Ty) (y : Word) (h : y.toNat < 32) : (rep t y).toNat = y.toNat := by
  cases t
  · rfl
  · show (y.toInt).toNat = y.toNat
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; simp

theorem int_moves (op : Bin) (x y : Word) (hs : op.shifts = false) :
    pyInt op (rep .int x) (rep .int y) = (cInt op x y).map (rep .int) := by
  have hz : (rep .int y = 0) ↔ y = 0 := rep_zero .int y
  cases op
  case add => show some (wrapped (x.toInt + y.toInt)) = some (x + y).toInt; rw [wrapped_eq, BitVec.toInt_add]
  case sub => show some (wrapped (x.toInt - y.toInt)) = some (x - y).toInt; rw [wrapped_eq, BitVec.toInt_sub]
  case mul => show some (wrapped (x.toInt * y.toInt)) = some (x * y).toInt; rw [wrapped_eq, BitVec.toInt_mul]
  case div =>
    by_cases hy : y = 0
    · simp [pyInt, cInt, hy, rep]
    · have hi : ¬ rep .int y = 0 := fun h => hy (hz.mp h)
      simp only [pyInt, cInt, hy, hi, ite_false, Option.map_some]
      show some (wrapped (x.toInt.tdiv y.toInt)) = some (x.sdiv y).toInt
      rw [wrapped_eq, BitVec.toInt_sdiv]
  case rem =>
    by_cases hy : y = 0
    · simp [pyInt, cInt, hy, rep]
    · have hi : ¬ rep .int y = 0 := fun h => hy (hz.mp h)
      simp only [pyInt, cInt, hy, hi, ite_false, Option.map_some]
      show some (x.toInt.tmod y.toInt) = some (x.srem y).toInt
      rw [BitVec.toInt_srem]
  case bitand => simp only [pyInt, ofInt_rep]; rfl
  case bitor => simp only [pyInt, ofInt_rep]; rfl
  case bitxor => simp only [pyInt, ofInt_rep]; rfl
  case shl => exact absurd hs (by decide)
  case shr => exact absurd hs (by decide)

/-- A shift moves with a count of either type. -/
theorem shift_moves (op : Bin) (t u : Ty) (x y : Word) (hs : op.shifts = true) (h : y.toNat < 32) :
    python.bin op t (rep t x) (rep u y) = (c.bin op t x y).map (rep t) := by
  have hc := count_moves u y h
  have hp : (2 : Int) ^ y.toNat = ((2 ^ y.toNat : Nat) : Int) := by simp
  cases t
  · have := word_moves op x y (fun _ => h)
    have hw := count_moves .word y h
    cases op <;> first | exact absurd hs (by decide) | skip
    · simp only [python, pyWord, hc]; simp only [pyWord, hw] at this; exact this
    · simp only [python, pyWord, hc]; simp only [pyWord, hw] at this; exact this
  · cases op <;> first | exact absurd hs (by decide) | skip
    · simp only [python, c, pyInt, cInt, cWord, hc, h, ite_true, Option.map_some]
      show some (wrapped (x.toInt * 2 ^ y.toNat)) = some (rep .int (x <<< y.toNat))
      have : BitVec.ofInt 32 (x.toInt * 2 ^ y.toNat) = x <<< y.toNat := by
        rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, hp, BitVec.ofInt_natCast, BitVec.shiftLeft_eq_mul_twoPow]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_twoPow]
      unfold wrapped; rw [this]
    · simp only [python, c, pyInt, cInt, hc, h, ite_true, Option.map_some]
      show some (Int.fdiv x.toInt (2 ^ y.toNat)) = some (x.sshiftRight y.toNat).toInt
      rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

theorem bin_moves (op : Bin) (t u : Ty) (x y : Word) (h : if op.shifts then y.toNat < 32 else u = t) :
    python.bin op t (rep t x) (rep u y) = (c.bin op t x y).map (rep t) := by
  cases hs : op.shifts
  · simp only [hs, Bool.false_eq_true, ite_false] at h
    subst h
    cases u
    · exact word_moves op x y (fun h => absurd h (by simp [hs]))
    · exact int_moves op x y hs
  · simp only [hs, ite_true] at h
    exact shift_moves op t u x y hs h

theorem un_moves (op : Un) (t : Ty) (x : Word) : python.un op t (rep t x) = rep t (c.un op t x) := by
  cases op <;> cases t
  · exact congrArg (rep .word) (Lng.python.neg x)
  · show wrapped (-x.toInt) = (-x).toInt
    rw [wrapped_eq, BitVec.toInt_neg]
  · exact congrArg (rep .word) (Lng.python.not x)
  · show -x.toInt - 1 = (~~~x).toInt
    have hx := x.isLt
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
    split <;> split <;> omega

theorem cast_moves (t u : Ty) (x : Word) : python.cast t (rep u x) = rep t (c.cast t x) := by
  cases t
  · show rep .word (BitVec.ofInt 32 (rep u x)) = _; rw [ofInt_rep]; rfl
  · show rep .int (BitVec.ofInt 32 (rep u x)) = _; rw [ofInt_rep]; rfl

theorem cmp_moves (op : Cmp) (t : Ty) (x y : Word) : python.cmp op t (rep t x) (rep t y) = c.cmp op t x y := by
  have hi := rep_inj t x y
  cases op
  case eq =>
    show decide (rep t x = rep t y) = (x == y)
    by_cases h : x = y
    · simp [h]
    · have h' : ¬ rep t x = rep t y := fun e => h (hi.mp e)
      simp [h, h']
  case ne =>
    show decide (rep t x ≠ rep t y) = (x != y)
    by_cases h : x = y
    · simp [h]
    · have h' : ¬ rep t x = rep t y := fun e => h (hi.mp e)
      simp [h, h']
  all_goals
    cases t
    · simp [python, c, pyCmp, cCmp, rep, BitVec.ult, BitVec.ule]
    · simp [python, c, pyCmp, cCmp, rep, BitVec.slt, BitVec.sle]

theorem holds_moves (t : Ty) (x : Word) : python.holds (rep t x) = c.holds x := by
  show decide (rep t x ≠ 0) = (x != 0)
  by_cases h : x = 0
  · have h' := (rep_zero t x).mpr h
    simp [h, h']
    cases t <;> rfl
  · have h' : ¬ rep t x = 0 := fun e => h ((rep_zero t x).mp e)
    simp only [ne_eq, h', not_false_eq_true, decide_true]
    exact (bne_iff_ne.mpr h).symm

theorem flag_moves (t : Ty) (b : Bool) : Machine.flag python b = rep t (Machine.flag c b) := by
  cases t <;> cases b <;> rfl

theorem num_moves (t : Ty) (n : Int) (h : inRange t n = true) : python.num t n = rep t (c.num t n) := by
  cases t
  · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
    show n = ((BitVec.ofInt 32 n).toNat : Int)
    rw [BitVec.toNat_ofInt]
    omega
  · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
    show n = (BitVec.ofInt 32 n).toInt
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    omega

/-! ## The operators here are those of the atlas -/

/-- The anchor of each operator. -/
def anchor : Bin → String
  | .add => "add" | .sub => "take" | .mul => "product" | .div => "quotient" | .rem => "remainder" | .bitand => "both"
  | .bitor => "either" | .bitxor => "differ" | .shl => "up" | .shr => "down"

theorem signed_c (op : Bin) (x y : Word) (h : op.shifts = true → y.toNat < 32) :
    c.bin op .int x y = Lng.Relation.relation true (anchor op) x y := by
  cases op
  case shl =>
    have hc := h rfl
    simp [c, cInt, cWord, anchor, Lng.Relation.relation, Lng.Relation.count, hc, Nat.mod_eq_of_lt hc]
  case shr =>
    have hc := h rfl
    simp [c, cInt, anchor, Lng.Relation.relation, Lng.Relation.count, hc, Nat.mod_eq_of_lt hc]
  all_goals rfl

theorem chart_c (op : Bin) (x y : Word) (h : op.shifts = true → y.toNat < 32) :
    Lng.Any.c.sem op.word x y = c.bin op .word x y := by
  cases op <;> first | rfl | (have hc := h rfl; simp [c, cWord, hc]; rfl)

theorem chart_python (op : Bin) (x y : Word) (h : op.shifts = true → y.toNat < 32) :
    (Lng.Any.python.sem op.word x y).map (rep .word) = python.bin op .word (rep .word x) (rep .word y) := by
  have hm : op.word ∈ Lng.Any.shared := by cases op <;> decide
  have hd : Lng.Any.domain op.word y := by
    intro hs
    apply h
    cases op <;> first | rfl | exact absurd hs (by decide)
  have hw : python.bin op .word (rep .word x) (rep .word y) = (c.bin op .word x y).map (rep .word) := word_moves op x y h
  rw [hw, ← chart_c op x y h, Lng.Any.lift Lng.Any.c Lng.Any.python _ _ hm hm rfl x y hd hd]

/-! ## Each safe source moves -/

/-- The state of Python that holds the ints of a state of C, each read by the type of its name. -/
def ints (types : Types) (s : String → Word) : String → Int := fun x => rep (types x) (s x)

theorem ints_put (types : Types) (s : String → Word) (x : String) (v : Word) :
    put (ints types s) x (rep (types x) v) = ints types (put s x v) := by
  funext y
  by_cases h : y = x <;> simp [put, ints, h]

def Got.ints (t : Ty) : Got Word → Got Int
  | .value v o => .value (rep t v) o
  | .undefined => .undefined
  | .unfinished => .unfinished

/-- The ints of the arguments, each read by the type of its parameter. -/
def repAll : List (String × Ty) → List Word → List Int
  | (_, t) :: more, v :: vs => rep t v :: repAll more vs
  | _, _ => []

def Got.intsAll (parameters : List (String × Ty)) : Got (List Word) → Got (List Int)
  | .value vs o => .value (repAll parameters vs) o
  | .undefined => .undefined
  | .unfinished => .unfinished

def End.ints (types : Types) (answer : Option Ty) : End Word → End Int
  | .ended s o => .ended (Meaning.ints types s) o
  | .answered v o => .answered (v.map (rep (answer.getD .word))) o
  | .stopped s o => .stopped (Meaning.ints types s) o
  | .turned s o => .turned (Meaning.ints types s) o
  | .undefined => .undefined
  | .unfinished => .unfinished

theorem entered_moves (types : Types) :
    ∀ (parameters : List (String × Ty)) (vs : List Word), (∀ p ∈ parameters, types p.1 = p.2) →
      entered (python.num .word 0) parameters (repAll parameters vs) = ints types (entered (c.num .word 0) parameters vs)
  | [], vs, _ => by
    funext x; show (0 : Int) = rep (types x) 0
    exact ((rep_zero (types x) 0).mpr rfl).symm
  | (y, t) :: more, [], _ => by
    funext x; show (0 : Int) = rep (types x) 0
    exact ((rep_zero (types x) 0).mpr rfl).symm
  | (y, t) :: more, v :: vs, h => by
    have ht : types y = t := h (y, t) (List.mem_cons_self ..)
    have ih := entered_moves types more vs (fun p hp => h p (List.mem_cons_of_mem _ hp))
    show put (entered (python.num .word 0) more (repAll more vs)) y (rep t v) = ints types (put (entered (c.num .word 0) more vs) y v)
    rw [ih, ← ht, ints_put]

/-- The value of a count that `below` holds is below 32. -/
theorem below_moves (fs : List Function) :
    ∀ (e : Expr), below e = true → ∀ (n : Nat) (s : String → Word) (o o' : List Output) (v : Word),
      eval c fs n e s o = .value v o' → v.toNat < 32 := by
  have constant (t : Ty) (k : Int) (h0 : 0 ≤ k) (h1 : k < 32) : (c.num t k).toNat < 32 := by
    show (BitVec.ofInt 32 k).toNat < 32
    rw [BitVec.toNat_ofInt]
    omega
  intro e
  induction e with
  | num t k =>
    intro h n s o o' v hv
    simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => simp [eval] at hv
    | succ n =>
      simp only [eval, Got.value.injEq] at hv
      rw [← hv.1]
      exact constant t k h.1 h.2
  | bin op t l r ihl _ =>
    intro h n s o o' v hv
    cases n with
    | zero => simp [eval] at hv
    | succ n =>
      simp only [eval] at hv
      cases hx : eval c fs n l s o with
      | undefined => simp [hx, Got.then] at hv
      | unfinished => simp [hx, Got.then] at hv
      | value x o1 =>
        cases hy : eval c fs n r s o1 with
        | undefined => simp [hx, hy, Got.then] at hv
        | unfinished => simp [hx, hy, Got.then] at hv
        | value y o2 =>
          simp only [hx, hy, Got.then] at hv
          unfold below at h
          split at h
          · simp_all
          · rename_i u l' u' k heq
            injection heq with e1 e2 e3 e4
            subst e1; subst e3; subst e4
            have hv' : v = x &&& y := by
              have : c.bin .bitand t x y = some (x &&& y) := by cases t <;> rfl
              rw [this] at hv
              simp only [orUndefined, Got.value.injEq] at hv
              exact hv.1.symm
            rw [hv', BitVec.toNat_and]
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with h | h
            · refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
              cases n with
              | zero => simp [eval] at hy
              | succ n =>
                simp only [eval, Got.value.injEq] at hy
                rw [← hy.1]
                exact constant _ k h.1 h.2
            · exact Nat.lt_of_le_of_lt Nat.and_le_left (ihl h n s o o1 x hx)
          · rename_i l' u' k heq
            injection heq with e1 e2 e3 e4
            subst e1; subst e2; subst e4
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hyk : y.toNat = k.toNat := by
              cases n with
              | zero => simp [eval] at hy
              | succ n =>
                simp only [eval, Got.value.injEq] at hy
                rw [← hy.1]
                show (BitVec.ofInt 32 k).toNat = k.toNat
                rw [BitVec.toNat_ofInt]
                omega
            simp only [c, cWord] at hv
            split at hv
            · simp [orUndefined] at hv
            · simp only [orUndefined, Got.value.injEq] at hv
              rw [← hv.1, BitVec.toNat_umod, hyk]
              exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
          · simp at h
  | _ => intro h; simp [below] at h

/-- `t.type` of the operand of a shift, and of each other operator. -/
theorem side_moves (fs : List Function) (op : Bin) (t : Ty) (r : Expr) (n : Nat) (s : String → Word) (o o' : List Output)
    (x y : Word) (h : (if op.shifts then below r else r.type == t) = true) (hy : eval c fs n r s o = .value y o') :
    python.bin op t (rep t x) (rep r.type y) = (c.bin op t x y).map (rep t) := by
  apply bin_moves
  cases hs : op.shifts
  · simp only [hs, Bool.false_eq_true, ite_false, beq_iff_eq] at h
    simpa using h
  · simp only [hs, ite_true] at h
    simpa using below_moves fs r h n s o o' y hy

/-! The type of each form of an expression. -/

theorem type_var (t : Ty) (x : String) : (Expr.var t x).type = t := rfl
theorem type_num (t : Ty) (k : Int) : (Expr.num t k).type = t := rfl
theorem type_bin (op : Bin) (t : Ty) (l r : Expr) : (Expr.bin op t l r).type = t := rfl
theorem type_un (op : Un) (t : Ty) (l : Expr) : (Expr.un op t l).type = t := rfl
theorem type_cast (t : Ty) (l : Expr) : (Expr.cast t l).type = t := rfl
theorem type_cmp (op : Cmp) (t : Ty) (l r : Expr) : (Expr.cmp op t l r).type = .int := rfl
theorem type_unless (l : Expr) : (Expr.unless l).type = .int := rfl
theorem type_both (l r : Expr) : (Expr.both l r).type = .int := rfl
theorem type_either (l r : Expr) : (Expr.either l r).type = .int := rfl
theorem type_pick (t : Ty) (l a b : Expr) : (Expr.pick t l a b).type = t := rfl
theorem type_call (t : Ty) (f : String) (a : Expr) : (Expr.call t f a).type = t := rfl

/-- What each count of steps gives: the values of the expressions, those of the arguments, and the ends. -/
structure Moves (fs : List Function) (n : Nat) : Prop where
  eval : ∀ (types : Types) (e : Expr) (s : String → Word) (o : List Output), e.safe fs types = true →
    eval python fs n e (ints types s) o = (eval c fs n e s o).ints e.type
  args : ∀ (types : Types) (parameters : List (String × Ty)) (e : Expr) (s : String → Word) (o : List Output),
    e.safe fs types = true → fits parameters e = true →
    evalArgs python fs n e (ints types s) o = (evalArgs c fs n e s o).intsAll parameters
  run : ∀ (types : Types) (answer : Option Ty) (p : Program) (s : String → Word) (o : List Output),
    p.safe fs types answer = true → run python fs n p (ints types s) o = (run c fs n p s o).ints types answer

theorem called_safe (fs : List Function) (hf : ∀ f ∈ fs, f.safe fs = true) (name : String) (f : Function)
    (h : called fs name = some f) : (∀ p ∈ f.parameters, f.types p.1 = p.2) ∧ f.body.safe fs f.types f.answer = true := by
  have hm := hf f (List.mem_of_find?_eq_some h)
  simp only [Function.safe, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hm
  exact hm

theorem moves (fs : List Function) (hf : ∀ f ∈ fs, f.safe fs = true) : ∀ n, Moves fs n := by
  intro n
  induction n with
  | zero => constructor <;> intros <;> simp [Meaning.eval, Meaning.evalArgs, Meaning.run, Got.ints, Got.intsAll, End.ints]
  | succ n ih =>
    constructor
    · intro types e s o h
      cases e with
      | var t x =>
        simp only [Expr.safe, beq_iff_eq] at h
        simp only [Meaning.eval, Got.ints, type_var, ints, h]
      | num t k =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, Got.ints, type_num, num_moves t k h]
      | bin op t l r =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hl, hr⟩, ht⟩, hs⟩ := h
        simp only [Meaning.eval, ih.eval types l s o hl, type_bin]
        cases hx : Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, ih.eval types r s o1 hr]
          cases hy : Meaning.eval c fs n r s o1 with
          | undefined => rfl
          | unfinished => rfl
          | value y o2 =>
            simp only [Got.ints, ht, side_moves fs op t r n s o1 o2 x y hs hy]
            cases c.bin op t x y <;> rfl
      | un op t l =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        simp only [Meaning.eval, ih.eval types l s o h.1, type_un]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 => simp only [Got.ints, Got.then, h.2, un_moves]
      | cast t l =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, ih.eval types l s o h, type_cast]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 => simp only [Got.ints, Got.then, cast_moves]
      | cmp op t l r =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hl, hr⟩, ht⟩, hu⟩ := h
        simp only [Meaning.eval, ih.eval types l s o hl, type_cmp]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, ih.eval types r s o1 hr]
          cases Meaning.eval c fs n r s o1 with
          | undefined => rfl
          | unfinished => rfl
          | value y o2 => simp only [Got.ints, ht, hu, cmp_moves, flag_moves .int]
      | «unless» l =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, ih.eval types l s o h, type_unless]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 => simp only [Got.ints, Got.then, holds_moves, flag_moves .int]
      | both l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.eval types l s o h.1, type_both]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types r s o1 h.2]
          cases c.holds x
          · simp only [Bool.false_eq_true, ite_false, flag_moves .int]
          · simp only [ite_true]
            cases Meaning.eval c fs n r s o1 with
            | undefined => rfl
            | unfinished => rfl
            | value y o2 => simp only [Got.ints, holds_moves, flag_moves .int]
      | either l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.eval types l s o h.1, type_either]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types r s o1 h.2]
          cases c.holds x
          · simp only [Bool.false_eq_true, ite_false]
            cases Meaning.eval c fs n r s o1 with
            | undefined => rfl
            | unfinished => rfl
            | value y o2 => simp only [Got.ints, holds_moves, flag_moves .int]
          · simp only [ite_true, flag_moves .int]
      | pick t l a b =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hl, ha⟩, hb⟩, hta⟩, htb⟩ := h
        simp only [Meaning.eval, ih.eval types l s o hl, type_pick]
        cases Meaning.eval c fs n l s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types a s o1 ha, ih.eval types b s o1 hb, hta, htb]
          cases c.holds x <;> simp [Got.ints]
      | call t f a =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        obtain ⟨ha, hf'⟩ := h
        simp only [Meaning.eval, type_call]
        cases hc : called fs f with
        | none => rfl
        | some f =>
          simp only [hc, Bool.and_eq_true, beq_iff_eq] at hf'
          obtain ⟨hfit, hans⟩ := hf'
          obtain ⟨hpar, hbody⟩ := called_safe fs hf _ f hc
          simp only [ih.args types f.parameters a s o ha hfit]
          cases evalArgs c fs n a s o with
          | undefined => rfl
          | unfinished => rfl
          | value vs o1 =>
            simp only [Got.intsAll, Got.then]
            rw [entered_moves f.types f.parameters vs hpar, ih.run f.types f.answer f.body _ o1 hbody]
            cases Meaning.run c fs n f.body (entered (c.num .word 0) f.parameters vs) o1 with
            | answered v o2 => cases v <;> simp [End.ints, Got.ints, hans]
            | _ => rfl
      | arg _ _ => rfl
      | none => rfl
    · intro types parameters e s o h hfit
      cases e with
      | none =>
        cases parameters with
        | nil => rfl
        | cons p more => simp [fits] at hfit
      | arg first rest =>
        cases parameters with
        | nil => simp [fits] at hfit
        | cons p more =>
          obtain ⟨y, t⟩ := p
          simp only [fits, Bool.and_eq_true, beq_iff_eq] at hfit
          simp only [Expr.safe, Bool.and_eq_true] at h
          simp only [Meaning.evalArgs, ih.eval types first s o h.1]
          cases Meaning.eval c fs n first s o with
          | undefined => rfl
          | unfinished => rfl
          | value x o1 =>
            simp only [Got.ints, Got.then, ih.args types more rest s o1 h.2 hfit.2]
            cases evalArgs c fs n rest s o1 with
            | undefined => rfl
            | unfinished => rfl
            | value xs o2 => simp only [Got.intsAll, repAll, hfit.1]
      | _ => cases parameters <;> simp [fits] at hfit
    · intro types answer p s o h
      cases p with
      | done => rfl
      | set t x e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hx, ht⟩, he⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | undefined => rfl
        | unfinished => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end]
          rw [ht, ← hx, ints_put]
          exact ih.run types answer rest _ o1 hr
      | update op x e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hx, he⟩, hs⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types e s o he]
        cases hv : Meaning.eval c fs n e s o with
        | undefined => rfl
        | unfinished => rfl
        | value v o1 =>
          have hb := side_moves fs op .word e n s o o1 (s x) v hs hv
          have hi : ints types s x = rep .word (s x) := by simp only [ints, hx]
          simp only [Got.ints, Got.end, hi, hb]
          cases c.bin op .word (s x) v with
          | none => rfl
          | some w =>
            simp only [Option.map_some]
            have hw : rep .word w = rep (types x) w := by rw [hx]
            rw [hw, ints_put]
            exact ih.run types answer rest _ o1 hr
      | out e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, ih.eval types e s o h.1]
        cases Meaning.eval c fs n e s o with
        | undefined => rfl
        | unfinished => rfl
        | value v o1 => exact ih.run types answer rest s _ h.2
      | text t rest =>
        simp only [Program.safe] at h
        exact ih.run types answer rest s _ h
      | act f a rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨ha, hf'⟩, hr⟩ := h
        simp only [Meaning.run]
        cases hc : called fs f with
        | none => rfl
        | some f =>
          simp only [hc] at hf'
          obtain ⟨hpar, hbody⟩ := called_safe fs hf _ f hc
          simp only [ih.args types f.parameters a s o ha hf']
          cases evalArgs c fs n a s o with
          | undefined => rfl
          | unfinished => rfl
          | value vs o1 =>
            simp only [Got.intsAll, Got.end]
            rw [entered_moves f.types f.parameters vs hpar, ih.run f.types f.answer f.body _ o1 hbody]
            cases Meaning.run c fs n f.body (entered (c.num .word 0) f.parameters vs) o1 with
            | answered v o2 => exact ih.run types answer rest s o2 hr
            | ended s' o2 => exact ih.run types answer rest s o2 hr
            | _ => rfl
      | branch t yes no rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨ht, hy⟩, hn⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types t s o ht]
        cases Meaning.eval c fs n t s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.end, holds_moves]
          have hb : (if c.holds x = true then yes else no).safe fs types answer = true := by
            cases c.holds x <;> simp [hy, hn]
          rw [ih.run types answer _ s o1 hb]
          cases Meaning.run c fs n (if c.holds x = true then yes else no) s o1 with
          | ended s' o2 => exact ih.run types answer rest s' o2 hr
          | _ => rfl
      | loop t body rest =>
        have hall := h
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨ht, hb⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types t s o ht]
        cases Meaning.eval c fs n t s o with
        | undefined => rfl
        | unfinished => rfl
        | value x o1 =>
          simp only [Got.ints, Got.end, holds_moves]
          cases c.holds x
          · simp only [Bool.false_eq_true, ite_false]
            exact ih.run types answer rest s o1 hr
          · simp only [ite_true]
            rw [ih.run types answer body s o1 hb]
            cases Meaning.run c fs n body s o1 with
            | ended s' o2 => exact ih.run types answer _ s' o2 hall
            | turned s' o2 => exact ih.run types answer _ s' o2 hall
            | stopped s' o2 => exact ih.run types answer rest s' o2 hr
            | _ => rfl
      | ret e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨he, ha⟩, _⟩ := h
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | undefined => rfl
        | unfinished => rfl
        | value v o1 => simp [Got.ints, Got.end, End.ints, ha]
      | leave rest => rfl
      | stop rest => rfl
      | next rest => rfl

/-! ## A whole source -/

/-- How a whole source ends: with its outputs, with no value, or with no fuel left. -/
inductive Result
  | outputs (written : List Output)
  | undefined
  | unfinished
  deriving DecidableEq

def result {V : Type} : End V → Result
  | .ended _ o | .answered _ o | .stopped _ o | .turned _ o => .outputs o
  | .undefined => .undefined
  | .unfinished => .unfinished

/-- The result of a source after at most `fuel` steps. Each variable starts at 0, and the reader refuses a source that
reads one before it has a value. -/
def results {V : Type} (M : Machine V) (fuel : Nat) (source : Source) : Result :=
  result (run M source.functions fuel source.main (fun _ => M.num .word 0) [])

theorem same_outputs (source : Source) (h : source.safe = true) (fuel : Nat) :
    results python fuel source = results c fuel source := by
  simp only [Source.safe, Bool.and_eq_true, List.all_eq_true] at h
  have hz : (fun _ => python.num .word 0) = ints (typesOf source.main.sets) (fun _ => c.num .word 0) := by
    funext x
    exact ((rep_zero _ 0).mpr rfl).symm
  unfold results
  rw [hz, (moves source.functions h.1 fuel).run _ none source.main _ [] h.2]
  cases run c source.functions fuel source.main (fun _ => c.num .word 0) [] <;> rfl

end Lng.Meaning
