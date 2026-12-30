import LngProgram
import Lng.any
import Lng.relation

/-!
# A program has the same outputs in C and in Python

C holds each value as a word of 32 places, and its type tells how an operator reads it. Python holds each value as an
int: from 0 to 2^32 - 1 for a word, and from -2^31 to 2^31 - 1 for a signed word. A machine gives the values and the
operators of one language, and `run` is the same control for both.

A function takes an array as itself, and so the arrays lie in one heap. A run ends with its outputs and its status,
or as a failure, or it has no value, or it has no fuel left.

C gives no value to some steps, and here each of them has none. One is a signed result that does not fit, and one is a
quotient by 0. A count of a shift that is not below 32 has none. An index past its own size and a size below 1 have none.
A read of a variable or an element with no value yet has none. No target gives a value where the source has none.

* `word_moves`, `int_moves`: each operator of Python on two ints gives the int of the word that C gives.
* `signed_c`: where C gives a signed operator a value, that value is the relation of its anchor, read signed
  (`Lng/relation.lean`).
* `chart_c`, `chart_python`: the operators with no sign are the semantics of the two charts of `Lng/any.lean`.
* `moves`: each expression and each program of a safe source moves, for each state and each count of steps.
* `same_outputs`: a safe source ends the same way in C and in Python, with the same outputs.
-/

namespace Lng.Meaning

open LngProgram Lng.Ladder

/-! ## The machines -/

/-- The values of a language, its operators, the int that an output shows, and the place that an index gives. -/
structure Machine (V : Type) where
  num : Ty → Int → V
  bin : Bin → Ty → V → V → Option V
  un : Un → Ty → V → Option V
  cast : Ty → V → V
  cmp : Cmp → Ty → V → V → Bool
  holds : V → Bool
  flag : Bool → V
  shown : Ty → V → Int
  place : V → Nat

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

/-- The word of an int that `int32_t` holds. C gives no value to a signed result that does not fit (C11 6.5 paragraph 5). -/
def fit (n : Int) : Option Word := if -2147483648 ≤ n ∧ n < 2147483648 then some (BitVec.ofInt 32 n) else none

/-- C on `int32_t` (C11 6.5.5 to 6.5.7). A remainder has a value only where its quotient has one. A shift up has none for
a word below 0. -/
def cInt : Bin → Word → Word → Option Word
  | .add, x, y => fit (x.toInt + y.toInt)
  | .sub, x, y => fit (x.toInt - y.toInt)
  | .mul, x, y => fit (x.toInt * y.toInt)
  | .div, x, y => if y = 0 then none else fit (x.toInt.tdiv y.toInt)
  | .rem, x, y => if y = 0 then none else (fit (x.toInt.tdiv y.toInt)).map fun _ => x.srem y
  | .shl, x, y => if y.toNat < 32 ∧ 0 ≤ x.toInt then fit (x.toInt * 2 ^ y.toNat) else none
  | .shr, x, y => if y.toNat < 32 then some (x.sshiftRight y.toNat) else none
  | .bitand, x, y => some (x &&& y)
  | .bitor, x, y => some (x ||| y)
  | .bitxor, x, y => some (x ^^^ y)

def cUn : Un → Ty → Word → Option Word
  | .neg, .word, x => some (-x)
  | .neg, .int, x => fit (-x.toInt)
  | .not, _, x => some (~~~x)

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
  un := cUn
  cast := fun _ x => x
  cmp := cCmp
  holds := fun x => x != 0
  flag := fun b => if b then 1 else 0
  shown := rep
  place := fun x => x.toNat

/-- `x & 0xffffffff` of an int. -/
def masked (x : Int) : Int := rep .word (BitVec.ofInt 32 x)

/-- `ctypes.c_int32(x).value` of an int: its low 32 places, read signed. -/
def wrapped (x : Int) : Int := rep .int (BitVec.ofInt 32 x)

/-- `array.array("i", [x])[0]` of an int: the int itself, and an error where 32 places do not hold it. -/
def exact (x : Int) : Option Int := if -2147483648 ≤ x ∧ x < 2147483648 then some x else none

/-- Python on the ints of words with no sign (the Python reference, sections 6.6 to 6.9). `range(32).index(y)` is the
count itself, and an error where the count is not in the range. -/
def pyWord : Bin → Int → Int → Option Int
  | .add, x, y => some (masked (x + y))
  | .sub, x, y => some (masked (x - y))
  | .mul, x, y => some (masked (x * y))
  | .div, x, y => if y = 0 then none else some (Int.fdiv x y)
  | .rem, x, y => if y = 0 then none else some (Int.fmod x y)
  | .bitand, x, y => some ((x.toNat &&& y.toNat : Nat) : Int)
  | .bitor, x, y => some ((x.toNat ||| y.toNat : Nat) : Int)
  | .bitxor, x, y => some ((x.toNat ^^^ y.toNat : Nat) : Int)
  | .shl, x, y => if 0 ≤ y ∧ y < 32 then some (masked (x * 2 ^ y.toNat)) else none
  | .shr, x, y => if 0 ≤ y ∧ y < 32 then some (Int.fdiv x (2 ^ y.toNat)) else none

/-- Python on the ints of signed words, in the forms of python_signed.tsv. `&`, `|` and `^` read an int with its sign
repeated without end. Two ints of 32 places thus give the word operator on their words.

`int(x / y)` is the quotient cut toward 0. The double of `x / y` is off by at most 2^-22 / |y|, since both ints have 32
places. A quotient that is no whole number is at least 1 / |y| from the next one, and so the cut is exact. `math.fmod`
has no error, and it keeps the sign of the first int. `range(2147483648).index(x)` stops at an int below 0. -/
def pyInt : Bin → Int → Int → Option Int
  | .add, x, y => exact (x + y)
  | .sub, x, y => exact (x - y)
  | .mul, x, y => exact (x * y)
  | .div, x, y => if y = 0 then none else exact (x.tdiv y)
  | .rem, x, y => if y = 0 then none else (exact (x.tdiv y)).map fun _ => x.tmod y
  | .bitand, x, y => some (rep .int (BitVec.ofInt 32 x &&& BitVec.ofInt 32 y))
  | .bitor, x, y => some (rep .int (BitVec.ofInt 32 x ||| BitVec.ofInt 32 y))
  | .bitxor, x, y => some (rep .int (BitVec.ofInt 32 x ^^^ BitVec.ofInt 32 y))
  | .shl, x, y => if (0 ≤ y ∧ y < 32) ∧ 0 ≤ x then exact (x * 2 ^ y.toNat) else none
  | .shr, x, y => if 0 ≤ y ∧ y < 32 then some (Int.fdiv x (2 ^ y.toNat)) else none

def pyUn : Un → Ty → Int → Option Int
  | .neg, .word, x => some (masked (-x))
  | .not, .word, x => some (masked (-x - 1))
  | .neg, .int, x => exact (-x)
  | .not, .int, x => some (-x - 1)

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
  place := fun x => x.toNat

/-! ## The run -/

/-- An output: a value, or a text. -/
inductive Output
  | value (shown : Int)
  | text (value : String)
  deriving DecidableEq

/-- An array: the type of its elements, its sizes and its elements. An element with no value yet is none. -/
structure Row (V : Type) where
  type : Ty
  sizes : List Nat
  elements : List (Option V)

/-- What a run holds outside its variables: each array, and the outputs. -/
structure World (V : Type) where
  heap : List (Row V)
  outputs : List Output

/-- The variables of a function: the values, and the place of each array in the heap. A variable with no value yet is
none. -/
structure State (V : Type) where
  values : String → Option V
  refs : String → Option Nat

/-- An argument: a value, or the place of an array. -/
inductive Arg (V : Type)
  | value (v : V)
  | ref (place : Option Nat)

/-- Why a run gives no more: it has no value, or no fuel, or the program ended it. -/
inductive Over
  | undefined
  | unfinished
  | quit (status : Int) (outputs : List Output)
  | aborted (outputs : List Output)
  deriving DecidableEq

/-- What an expression gives: a value with the world after it, or the end of the run. -/
inductive Got (V W : Type)
  | value (v : W) (world : World V)
  | over (why : Over)

/-- How a program ends. -/
inductive End (V : Type)
  | ended (state : State V) (world : World V)
  | answered (v : Option V) (world : World V)
  | stopped (state : State V) (world : World V)
  | turned (state : State V) (world : World V)
  | over (why : Over)

def put {V : Type} (s : State V) (x : String) (v : Option V) : State V := { s with values := fun y => if y = x then v else s.values y }

def putRef {V : Type} (s : State V) (x : String) (r : Option Nat) : State V := { s with refs := fun y => if y = x then r else s.refs y }

/-- The state in which a function starts: each parameter with its argument, and no value for each other name. -/
def entered {V : Type} : List Parameter → List (Arg V) → State V
  | p :: more, a :: as => match a with
    | .value v => if p.array then entered more as else put (entered more as) p.name (some v)
    | .ref r => if p.array then putRef (entered more as) p.name r else entered more as
  | _, _ => ⟨fun _ => none, fun _ => none⟩

def Got.then {V W U : Type} (got : Got V W) (next : W → World V → Got V U) : Got V U :=
  match got with
  | .value v w => next v w
  | .over why => .over why

def Got.end {V W : Type} (got : Got V W) (next : W → World V → End V) : End V :=
  match got with
  | .value v w => next v w
  | .over why => .over why

def orUndefined {V : Type} (v : Option V) (w : World V) : Got V V :=
  match v with
  | some v => .value v w
  | none => .over .undefined

/-- The array of a name, with its place in the heap. -/
def World.array {V : Type} (w : World V) (s : State V) (x : String) : Option (Nat × Row V) :=
  match s.refs x with
  | none => none
  | some r => (w.heap[r]?).map fun a => (r, a)

/-- The place of an element from its indexes. None where one of them is past its own size, as C has it (C11 6.5.6
paragraph 8), or where their number is wrong. -/
def spot : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | size :: sizes, i :: more => if i < size then (spot sizes more).map (i * sizes.foldl (· * ·) 1 + ·) else none
  | _, _ => none

/-- One element, where the array holds the type `t`. None where the element is not there or has no value yet. -/
def World.load {V : Type} (w : World V) (s : State V) (t : Ty) (x : String) (indexes : List Nat) : Option V :=
  match w.array s x with
  | some (_, a) => if a.type = t then (spot a.sizes indexes).bind fun i => (a.elements[i]?).join else none
  | none => none

/-- The world after one element takes the value `v`, where the array holds the type `t`. -/
def World.save {V : Type} (w : World V) (s : State V) (t : Ty) (x : String) (indexes : List Nat) (v : V) : Option (World V) :=
  match w.array s x with
  | some (r, a) => if a.type = t then (spot a.sizes indexes).map fun i =>
      { w with heap := w.heap.set r ⟨a.type, a.sizes, a.elements.set i (some v)⟩ } else none
  | none => none

/-- The world after each element takes the value `v`, where the array holds the type `t`. -/
def World.fill {V : Type} (w : World V) (s : State V) (t : Ty) (x : String) (v : V) : Option (World V) :=
  match w.array s x with
  | some (r, a) => if a.type = t then some { w with heap := w.heap.set r ⟨a.type, a.sizes, a.elements.map fun _ => some v⟩ } else none
  | none => none

/-- The sizes of an array, where each of them is 1 or more (C11 6.7.6.2 paragraph 5). -/
def sized : List Int → Option (List Nat)
  | [] => some []
  | n :: more => if 1 ≤ n then (sized more).map (n.toNat :: ·) else none

/-- The elements of a new array: none of them has a value, or the first ones have theirs and the others are 0. -/
def elements {V : Type} (zero : V) (vs : List V) (count : Nat) : Option (List (Option V)) :=
  if vs.length ≤ count then
    some (if vs.isEmpty then List.replicate count none else vs.map some ++ List.replicate (count - vs.length) (some zero))
  else none

/-- The values among the arguments. -/
def valuesOf {V : Type} : List (Arg V) → List V
  | [] => []
  | .value v :: more => v :: valuesOf more
  | .ref _ :: more => valuesOf more

mutual

/-- The value of an expression in the state `s` and the world `w`. Each step takes one unit of fuel. -/
def eval {V : Type} (M : Machine V) (fs : List Function) : Nat → Expr → State V → World V → Got V V
  | 0, _, _, _ => .over .unfinished
  | n + 1, e, s, w =>
    match e with
    | .var _ x => orUndefined (s.values x) w
    | .num t k => .value (M.num t k) w
    | .bin op t l r => (eval M fs n l s w).then fun x w => (eval M fs n r s w).then fun y w => orUndefined (M.bin op t x y) w
    | .un op t l => (eval M fs n l s w).then fun x w => orUndefined (M.un op t x) w
    | .cast t l => (eval M fs n l s w).then fun x w => .value (M.cast t x) w
    | .cmp op t l r => (eval M fs n l s w).then fun x w => (eval M fs n r s w).then fun y w => .value (M.flag (M.cmp op t x y)) w
    | .unless l => (eval M fs n l s w).then fun x w => .value (M.flag (!M.holds x)) w
    | .both l r => (eval M fs n l s w).then fun x w =>
      if M.holds x then (eval M fs n r s w).then fun y w => .value (M.flag (M.holds y)) w else .value (M.flag false) w
    | .either l r => (eval M fs n l s w).then fun x w =>
      if M.holds x then .value (M.flag true) w else (eval M fs n r s w).then fun y w => .value (M.flag (M.holds y)) w
    | .pick _ t a b => (eval M fs n t s w).then fun x w => if M.holds x then eval M fs n a s w else eval M fs n b s w
    | .at_ t x is => (evalArgs M fs n is s w).then fun is w => orUndefined (w.load s t x ((valuesOf is).map M.place)) w
    | .call _ f args =>
      match called fs f with
      | none => .over .undefined
      | some f => (evalArgs M fs n args s w).then fun vs w =>
        match run M fs n f.body (entered f.parameters vs) w with
        | .answered (some v) w => .value v w
        | .over why => .over why
        | _ => .over .undefined
    | .ref .. | .arg .. | .none => .over .undefined

/-- The arguments of a chain, from the first to the last. -/
def evalArgs {V : Type} (M : Machine V) (fs : List Function) : Nat → Expr → State V → World V → Got V (List (Arg V))
  | 0, _, _, _ => .over .unfinished
  | n + 1, e, s, w =>
    match e with
    | .none => .value [] w
    | .arg (.ref _ x) rest => (evalArgs M fs n rest s w).then fun xs w => .value (.ref (s.refs x) :: xs) w
    | .arg first rest => (eval M fs n first s w).then fun x w => (evalArgs M fs n rest s w).then fun xs w => .value (.value x :: xs) w
    | _ => .over .undefined

/-- The end of a program from the state `s` and the world `w`. -/
def run {V : Type} (M : Machine V) (fs : List Function) : Nat → Program → State V → World V → End V
  | 0, _, _, _ => .over .unfinished
  | n + 1, p, s, w =>
    match p with
    | .done => .ended s w
    | .marks _ rest | .note _ _ rest => run M fs n rest s w
    | .set _ x e rest | .bind _ x e rest => (eval M fs n e s w).end fun v w => run M fs n rest (put s x (some v)) w
    | .declare _ x rest => run M fs n rest (put s x none) w
    | .update op x e rest => (eval M fs n e s w).end fun v w =>
      match (s.values x).bind fun u => M.bin op .word u v with
      | some v => run M fs n rest (put s x (some v)) w
      | none => .over .undefined
    | .out e rest => (eval M fs n e s w).end fun v w => run M fs n rest s { w with outputs := w.outputs ++ [.value (M.shown e.type v)] }
    | .text t rest => run M fs n rest s { w with outputs := w.outputs ++ [.text t] }
    | .act f args rest =>
      match called fs f with
      | none => .over .undefined
      | some f => (evalArgs M fs n args s w).end fun vs w =>
        match run M fs n f.body (entered f.parameters vs) w with
        | .answered _ w => run M fs n rest s w
        | .ended _ w => run M fs n rest s w
        | .over why => .over why
        | _ => .over .undefined
    | .branch t yes no rest => (if t = .none then Got.value (M.flag true) w else eval M fs n t s w).end fun x w =>
      match run M fs n (if M.holds x then yes else no) s w with
      | .ended s w => run M fs n rest s w
      | other => other
    | .loop t body rest => (eval M fs n t s w).end fun x w =>
      if M.holds x then
        match run M fs n body s w with
        | .ended s w => run M fs n (.loop t body rest) s w
        | .turned s w => run M fs n (.loop t body rest) s w
        | .stopped s w => run M fs n rest s w
        | other => other
      else run M fs n rest s w
    | .for_ first t step body rest =>
      match run M fs n first s w with
      | .ended s w =>
        (if t = .none then Got.value (M.flag true) w else eval M fs n t s w).end fun x w =>
          if M.holds x then
            match run M fs n body s w with
            | .ended s w =>
              match run M fs n step s w with
              | .ended s w => run M fs n (.for_ .done t step body rest) s w
              | other => other
            | .turned s w =>
              match run M fs n step s w with
              | .ended s w => run M fs n (.for_ .done t step body rest) s w
              | other => other
            | .stopped s w => run M fs n rest s w
            | other => other
          else run M fs n rest s w
      | other => other
    | .ret e _ => (eval M fs n e s w).end fun v w => .answered (some v) w
    | .leave _ => .answered none w
    | .stop _ => .stopped s w
    | .next _ => .turned s w
    | .array t x sizes first rest => (evalArgs M fs n sizes s w).end fun ns w => (evalArgs M fs n first s w).end fun vs w =>
      match sized ((valuesOf ns).map (M.shown .int)) with
      | some sizes => match elements (M.num .word 0) (valuesOf vs) (sizes.foldl (· * ·) 1) with
        | some made => run M fs n rest (putRef s x (some w.heap.length)) { w with heap := w.heap ++ [⟨t, sizes, made⟩] }
        | none => .over .undefined
      | none => .over .undefined
    | .store t x is e rest => (eval M fs n e s w).end fun v w => (evalArgs M fs n is s w).end fun is w =>
      match w.save s t x ((valuesOf is).map M.place) v with
      | some w => run M fs n rest s w
      | none => .over .undefined
    | .clear t x b rest =>
      match w.fill s t x (M.num t (spread t b)) with
      | some w => run M fs n rest s w
      | none => .over .undefined
    | .quit e _ => (eval M fs n e s w).end fun v w => .over (.quit (M.shown e.type v) w.outputs)
    | .abort _ => .over (.aborted w.outputs)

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

theorem exact_fit (n : Int) : exact n = (fit n).map (rep .int) := by
  unfold exact fit
  by_cases h : -2147483648 ≤ n ∧ n < 2147483648
  · simp only [h, and_self, ite_true, Option.map_some]
    congr 1
    show n = (BitVec.ofInt 32 n).toInt
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    omega
  · simp [h]

/-- The count of a shift, read by either type, is in the range where its word is. -/
theorem count_range (t : Ty) (y : Word) : (0 ≤ rep t y ∧ rep t y < 32) ↔ y.toNat < 32 := by
  have hy := y.isLt
  cases t
  · show (0 ≤ (y.toNat : Int) ∧ (y.toNat : Int) < 32) ↔ _
    omega
  · show (0 ≤ y.toInt ∧ y.toInt < 32) ↔ _
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega

theorem count_moves (t : Ty) (y : Word) (h : y.toNat < 32) : (rep t y).toNat = y.toNat := by
  cases t
  · rfl
  · show (y.toInt).toNat = y.toNat
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; simp

theorem word_moves (op : Bin) (x y : Word) (hs : op.shifts = false) :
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
  case shl => exact absurd hs (by decide)
  case shr => exact absurd hs (by decide)

theorem int_moves (op : Bin) (x y : Word) (hs : op.shifts = false) :
    pyInt op (rep .int x) (rep .int y) = (cInt op x y).map (rep .int) := by
  have hz : (rep .int y = 0) ↔ y = 0 := rep_zero .int y
  cases op
  case add => exact exact_fit _
  case sub => exact exact_fit _
  case mul => exact exact_fit _
  case div =>
    by_cases hy : y = 0
    · simp [pyInt, cInt, hy, rep]
    · have hi : ¬ rep .int y = 0 := fun h => hy (hz.mp h)
      simp only [pyInt, cInt, hy, hi, ite_false]
      exact exact_fit _
  case rem =>
    by_cases hy : y = 0
    · simp [pyInt, cInt, hy, rep]
    · have hi : ¬ rep .int y = 0 := fun h => hy (hz.mp h)
      simp only [pyInt, cInt, hy, hi, ite_false, exact_fit, Option.map_map]
      show Option.map _ (fit (x.toInt.tdiv y.toInt)) = Option.map _ (fit (x.toInt.tdiv y.toInt))
      congr 1
      funext _
      exact (BitVec.toInt_srem x y).symm
  case bitand => simp only [pyInt, ofInt_rep]; rfl
  case bitor => simp only [pyInt, ofInt_rep]; rfl
  case bitxor => simp only [pyInt, ofInt_rep]; rfl
  case shl => exact absurd hs (by decide)
  case shr => exact absurd hs (by decide)

/-- A shift moves with a count of either type, and it has no value in either language where the count is not below 32. -/
theorem shift_moves (op : Bin) (t u : Ty) (x y : Word) (hs : op.shifts = true) :
    python.bin op t (rep t x) (rep u y) = (c.bin op t x y).map (rep t) := by
  have hr := count_range u y
  by_cases h : y.toNat < 32
  · have hc := count_moves u y h
    have hr' := hr.mpr h
    have hp : (2 : Int) ^ y.toNat = ((2 ^ y.toNat : Nat) : Int) := by simp
    cases t
    · cases op <;> first | exact absurd hs (by decide) | skip
      · have hm := (Lng.python.shl x y h).trans (Lng.c.shl x y h).symm
        simp only [python, c, pyWord, cWord, hc, hr', h, and_self, ite_true, Option.map_some]
        exact congrArg (fun w => some (rep .word w)) hm
      · simp only [python, c, pyWord, cWord, hc, hr', h, and_self, ite_true, Option.map_some]
        show some (Int.fdiv (x.toNat : Int) (2 ^ y.toNat)) = some (((x >>> y.toNat).toNat : Nat) : Int)
        rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
    · cases op <;> first | exact absurd hs (by decide) | skip
      · simp only [python, c, pyInt, cInt, hc, hr', h, and_self, true_and]
        show (if 0 ≤ x.toInt then exact (x.toInt * 2 ^ y.toNat) else none) = _
        by_cases hx : 0 ≤ x.toInt
        · simp only [hx, ite_true]; exact exact_fit _
        · simp [hx]
      · simp only [python, c, pyInt, cInt, hc, hr', h, and_self, ite_true, Option.map_some]
        show some (Int.fdiv x.toInt (2 ^ y.toNat)) = some (x.sshiftRight y.toNat).toInt
        rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  · have hr' : ¬ (0 ≤ rep u y ∧ rep u y < 32) := fun e => h (hr.mp e)
    cases t <;> cases op <;> first | exact absurd hs (by decide) | simp only [python, c, pyWord, cWord, pyInt, cInt, hr', h, false_and, ite_false, Option.map_none]

theorem bin_moves (op : Bin) (t u : Ty) (x y : Word) (h : op.shifts = true ∨ u = t) :
    python.bin op t (rep t x) (rep u y) = (c.bin op t x y).map (rep t) := by
  cases hs : op.shifts
  · have hu : u = t := by simpa [hs] using h
    subst hu
    cases u
    · exact word_moves op x y hs
    · exact int_moves op x y hs
  · exact shift_moves op t u x y hs

theorem un_moves (op : Un) (t : Ty) (x : Word) : python.un op t (rep t x) = (c.un op t x).map (rep t) := by
  cases op <;> cases t
  · exact congrArg (fun w => some (rep .word w)) (Lng.python.neg x)
  · exact exact_fit _
  · exact congrArg (fun w => some (rep .word w)) (Lng.python.not x)
  · show some (-x.toInt - 1) = some (~~~x).toInt
    have hx := x.isLt
    congr 1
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

theorem fit_word (n : Int) (z : Word) (h : fit n = some z) : z = BitVec.ofInt 32 n := by
  unfold fit at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

/-- Where C gives a signed operator a value, that value is the relation of its anchor, read signed. -/
theorem signed_c (op : Bin) (x y z : Word) (h : c.bin op .int x y = some z) :
    Lng.Relation.relation true (anchor op) x y = some z := by
  have hz : BitVec.ofInt 32 x.toInt = x := BitVec.ofInt_toInt
  have hw : BitVec.ofInt 32 y.toInt = y := BitVec.ofInt_toInt
  cases op
  case add =>
    rw [fit_word _ z h, BitVec.ofInt_add, hz, hw]; rfl
  case sub =>
    rw [fit_word _ z h, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, hz, hw, ← BitVec.sub_eq_add_neg]; rfl
  case mul =>
    rw [fit_word _ z h, BitVec.ofInt_mul, hz, hw]; rfl
  case div =>
    simp only [c, cInt] at h
    by_cases hy : y = 0
    · simp [hy] at h
    · simp only [hy, ite_false] at h
      have hd : z = x.sdiv y := by
        rw [fit_word _ z h]
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
      simp [anchor, Lng.Relation.relation, hd]
      exact hy
  case rem =>
    simp only [c, cInt] at h
    by_cases hy : y = 0
    · simp [hy] at h
    · simp only [hy, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hd⟩ := h
      simp [anchor, Lng.Relation.relation, hd]
      exact hy
  case shl =>
    simp only [c, cInt] at h
    split at h
    · rename_i hc
      have hp : (2 : Int) ^ y.toNat = ((2 ^ y.toNat : Nat) : Int) := by simp
      have hd : z = x <<< y.toNat := by
        rw [fit_word _ z h, BitVec.ofInt_mul, hz, hp, BitVec.ofInt_natCast, BitVec.shiftLeft_eq_mul_twoPow]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_twoPow]
      simp [anchor, Lng.Relation.relation, Lng.Relation.count, hc.1, Nat.mod_eq_of_lt hc.1, hd]
    · simp at h
  case shr =>
    simp only [c, cInt] at h
    split at h
    · rename_i hc
      have hd := Option.some.inj h
      simp [anchor, Lng.Relation.relation, Lng.Relation.count, hc, Nat.mod_eq_of_lt hc, hd]
    · simp at h
  all_goals exact h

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
  have hw : python.bin op .word (rep .word x) (rep .word y) = (c.bin op .word x y).map (rep .word) :=
    bin_moves op .word .word x y (Or.inr rfl)
  rw [hw, ← chart_c op x y h, Lng.Any.lift Lng.Any.c Lng.Any.python _ _ hm hm rfl x y hd hd]

/-! ## Each safe source moves -/

/-- The state of Python that holds the ints of a state of C, each read by the type of its name. -/
def State.ints (types : Types) (s : State Word) : State Int := ⟨fun x => (s.values x).map (rep (types x)), s.refs⟩

def Row.ints (a : Row Word) : Row Int := ⟨a.type, a.sizes, a.elements.map (Option.map (rep a.type))⟩

/-- The world of Python that holds the ints of a world of C. Each array has the type of its elements. -/
def World.ints (w : World Word) : World Int := ⟨w.heap.map Row.ints, w.outputs⟩

def Arg.ints (t : Ty) : Arg Word → Arg Int
  | .value v => .value (rep t v)
  | .ref r => .ref r

/-- The ints of the arguments, each read by the type of its parameter. -/
def repAll : List Parameter → List (Arg Word) → List (Arg Int)
  | p :: more, a :: as => a.ints p.type :: repAll more as
  | _, _ => []

def Got.ints {W U : Type} (f : W → U) : Got Word W → Got Int U
  | .value v w => .value (f v) w.ints
  | .over why => .over why

def End.ints (types : Types) (answer : Option Ty) : End Word → End Int
  | .ended s w => .ended (s.ints types) w.ints
  | .answered v w => .answered (v.map (rep (answer.getD .word))) w.ints
  | .stopped s w => .stopped (s.ints types) w.ints
  | .turned s w => .turned (s.ints types) w.ints
  | .over why => .over why

theorem ints_put (types : Types) (s : State Word) (x : String) (v : Option Word) :
    put (s.ints types) x (v.map (rep (types x))) = (put s x v).ints types := by
  unfold put State.ints
  congr 1
  funext y
  by_cases h : y = x <;> simp [h]

theorem ints_putRef (types : Types) (s : State Word) (x : String) (r : Option Nat) :
    putRef (s.ints types) x r = (putRef s x r).ints types := rfl

theorem places_moves (vs : List Word) : (vs.map (rep .word)).map python.place = vs.map c.place := by
  rw [List.map_map]
  congr 1

theorem array_moves (types : Types) (w : World Word) (s : State Word) (x : String) :
    w.ints.array (s.ints types) x = (w.array s x).map fun a => (a.1, a.2.ints) := by
  unfold World.array World.ints State.ints
  cases s.refs x with
  | none => rfl
  | some r =>
    simp only [List.getElem?_map]
    cases w.heap[r]? <;> rfl

theorem load_moves (types : Types) (w : World Word) (s : State Word) (t : Ty) (x : String) (is : List Nat) :
    w.ints.load (s.ints types) t x is = (w.load s t x is).map (rep t) := by
  unfold World.load
  rw [array_moves]
  cases w.array s x with
  | none => rfl
  | some a =>
    obtain ⟨r, ⟨u, sizes, vs⟩⟩ := a
    simp only [Option.map_some, Row.ints]
    by_cases h : u = t
    · subst h
      simp only [ite_true]
      cases spot sizes is with
      | none => rfl
      | some i =>
        simp only [Option.bind_some, List.getElem?_map]
        cases vs[i]? with
        | none => rfl
        | some v => cases v <;> rfl
    · simp [h]

theorem save_moves (types : Types) (w : World Word) (s : State Word) (t : Ty) (x : String) (is : List Nat) (v : Word) :
    w.ints.save (s.ints types) t x is (rep t v) = (w.save s t x is v).map World.ints := by
  unfold World.save
  rw [array_moves]
  cases w.array s x with
  | none => rfl
  | some a =>
    obtain ⟨r, ⟨u, sizes, vs⟩⟩ := a
    simp only [Option.map_some, Row.ints]
    by_cases h : u = t
    · subst h
      simp only [ite_true]
      cases spot sizes is with
      | none => rfl
      | some i => simp [World.ints, Row.ints, List.map_set]
    · simp [h]

theorem fill_moves (types : Types) (w : World Word) (s : State Word) (t : Ty) (x : String) (v : Word) :
    w.ints.fill (s.ints types) t x (rep t v) = (w.fill s t x v).map World.ints := by
  unfold World.fill
  rw [array_moves]
  cases w.array s x with
  | none => rfl
  | some a =>
    obtain ⟨r, ⟨u, sizes, vs⟩⟩ := a
    simp only [Option.map_some, Row.ints]
    by_cases h : u = t
    · subst h; simp [World.ints, Row.ints, List.map_set, Function.comp_def]
    · simp [h]

theorem values_moves (t : Ty) : ∀ as : List (Arg Word), valuesOf (as.map (Arg.ints t)) = (valuesOf as).map (rep t)
  | [] => rfl
  | .value v :: more => by simp [valuesOf, Arg.ints, values_moves t more]
  | .ref r :: more => by simp [valuesOf, Arg.ints, values_moves t more]

theorem zero_rep (t : Ty) : python.num .word 0 = rep t (c.num .word 0) := by
  show (0 : Int) = rep t 0
  exact ((rep_zero t 0).mpr rfl).symm

theorem sizes_moves (vs : List Word) : (vs.map (rep .int)).map (python.shown .int) = vs.map (c.shown .int) := by
  rw [List.map_map]
  congr 1

theorem elements_moves (t : Ty) (vs : List Word) (n : Nat) :
    elements (python.num .word 0) (vs.map (rep t)) n = (elements (c.num .word 0) vs n).map (List.map (Option.map (rep t))) := by
  unfold elements
  rw [List.length_map]
  by_cases h : vs.length ≤ n
  · simp only [h, ite_true, Option.map_some, zero_rep t]
    cases vs with
    | nil => simp
    | cons v more => simp
  · simp [h]

theorem entered_moves (types : Types) :
    ∀ (parameters : List Parameter) (vs : List (Arg Word)), (∀ p ∈ parameters, p.array = true ∨ types p.name = p.type) →
      entered parameters (repAll parameters vs) = (entered parameters vs).ints types
  | [], vs, _ => rfl
  | p :: more, [], _ => rfl
  | p :: more, a :: as, h => by
    have ih := entered_moves types more as (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self ..)
    cases a with
    | ref r =>
      simp only [repAll, Arg.ints, entered]
      cases p.array
      · simpa using ih
      · simp only [ite_true]; rw [ih, ints_putRef]
    | value v =>
      simp only [repAll, Arg.ints, entered]
      cases ha : p.array
      · have ht : types p.name = p.type := by simpa [ha] using hp
        simp only [Bool.false_eq_true, ite_false]
        rw [ih, ← ht, ← ints_put, Option.map_some]
      · simpa using ih

/-- The value of a count that `below` holds is below 32. -/
theorem below_moves (fs : List Function) :
    ∀ (e : Expr), below e = true → ∀ (n : Nat) (s : State Word) (o o' : World Word) (v : Word),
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
      | over why => simp [hx, Got.then] at hv
      | value x o1 =>
        cases hy : eval c fs n r s o1 with
        | over why => simp [hx, hy, Got.then] at hv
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

/-- An operator moves with a count of either type, and with two words of one type. -/
theorem side_moves (op : Bin) (t : Ty) (r : Expr)
    (x y : Word) (h : (op.shifts || r.type == t) = true) :
    python.bin op t (rep t x) (rep r.type y) = (c.bin op t x y).map (rep t) := by
  apply bin_moves
  simpa [Bool.or_eq_true] using h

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
theorem type_at (t : Ty) (x : String) (i : Expr) : (Expr.at_ t x i).type = t := rfl
theorem type_call (t : Ty) (f : String) (a : Expr) : (Expr.call t f a).type = t := rfl

/-- What each count of steps gives: the values of the expressions, those of the arguments, and the ends. -/
structure Moves (fs : List Function) (n : Nat) : Prop where
  eval : ∀ (types : Types) (e : Expr) (s : State Word) (w : World Word), e.safe fs types = true →
    eval python fs n e (s.ints types) w.ints = (eval c fs n e s w).ints (rep e.type)
  args : ∀ (types : Types) (parameters : List Parameter) (e : Expr) (s : State Word) (w : World Word),
    e.safe fs types = true → fits parameters e = true →
    evalArgs python fs n e (s.ints types) w.ints = (evalArgs c fs n e s w).ints (repAll parameters)
  each : ∀ (types : Types) (t : Ty) (e : Expr) (s : State Word) (w : World Word),
    e.safe fs types = true → e.each t = true →
    evalArgs python fs n e (s.ints types) w.ints = (evalArgs c fs n e s w).ints (List.map (Arg.ints t))
  run : ∀ (types : Types) (answer : Option Ty) (p : Program) (s : State Word) (w : World Word),
    p.safe fs types answer = true → run python fs n p (s.ints types) w.ints = (run c fs n p s w).ints types answer

theorem called_safe (fs : List Function) (hf : ∀ f ∈ fs, f.safe fs = true) (name : String) (f : Function)
    (h : called fs name = some f) :
    (∀ p ∈ f.parameters, p.array = true ∨ f.types p.name = p.type) ∧ f.body.safe fs f.types f.answer = true := by
  have hm := hf f (List.mem_of_find?_eq_some h)
  simp only [Function.safe, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  exact hm

/-- A test moves, and one that is not there holds in both languages. -/
theorem tested_moves {fs : List Function} {n : Nat} (types : Types) (t : Expr) (s : State Word) (w : World Word)
    (h : eval python fs n t (s.ints types) w.ints = (eval c fs n t s w).ints (rep t.type)) :
    (if t = .none then Got.value (Machine.flag python true) w.ints else eval python fs n t (s.ints types) w.ints) =
      (if t = .none then Got.value (Machine.flag c true) w else eval c fs n t s w).ints (rep t.type) := by
  by_cases hn : t = .none
  · simp only [hn, ite_true, Got.ints]
    exact congrArg (fun v => Got.value v w.ints) (flag_moves _ true)
  · simp only [hn, ite_false]
    exact h

theorem moves (fs : List Function) (hf : ∀ f ∈ fs, f.safe fs = true) : ∀ n, Moves fs n := by
  intro n
  induction n with
  | zero => constructor <;> intros <;> simp [Meaning.eval, Meaning.evalArgs, Meaning.run, Got.ints, End.ints]
  | succ n ih =>
    constructor
    · intro types e s o h
      cases e with
      | var t x =>
        simp only [Expr.safe, beq_iff_eq] at h
        simp only [Meaning.eval, type_var, State.ints, h]
        cases s.values x <;> rfl
      | num t k =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, Got.ints, type_num, num_moves t k h]
      | bin op t l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨hl, hr⟩, ht⟩, hs⟩ := h
        have ht := beq_iff_eq.mp ht
        simp only [Meaning.eval, ih.eval types l s o hl, type_bin]
        cases hx : Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, ih.eval types r s o1 hr]
          cases Meaning.eval c fs n r s o1 with
          | over why => rfl
          | value y o2 =>
            simp only [Got.ints, ht, side_moves op t r x y hs]
            cases c.bin op t x y <;> rfl
      | un op t l =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        simp only [Meaning.eval, ih.eval types l s o h.1, type_un]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, h.2, un_moves]
          cases c.un op t x <;> rfl
      | cast t l =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, ih.eval types l s o h, type_cast]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 => simp only [Got.ints, Got.then, cast_moves]
      | cmp op t l r =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hl, hr⟩, ht⟩, hu⟩ := h
        simp only [Meaning.eval, ih.eval types l s o hl, type_cmp]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, ih.eval types r s o1 hr]
          cases Meaning.eval c fs n r s o1 with
          | over why => rfl
          | value y o2 => simp only [Got.ints, ht, hu, cmp_moves, flag_moves .int]
      | «unless» l =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, ih.eval types l s o h, type_unless]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 => simp only [Got.ints, Got.then, holds_moves, flag_moves .int]
      | both l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.eval types l s o h.1, type_both]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types r s o1 h.2]
          cases c.holds x
          · simp only [Bool.false_eq_true, ite_false, flag_moves .int]
          · simp only [ite_true]
            cases Meaning.eval c fs n r s o1 with
            | over why => rfl
            | value y o2 => simp only [Got.ints, holds_moves, flag_moves .int]
      | either l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.eval types l s o h.1, type_either]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types r s o1 h.2]
          cases c.holds x
          · simp only [Bool.false_eq_true, ite_false]
            cases Meaning.eval c fs n r s o1 with
            | over why => rfl
            | value y o2 => simp only [Got.ints, holds_moves, flag_moves .int]
          · simp only [ite_true, flag_moves .int]
      | pick t l a b =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hl, ha⟩, hb⟩, hta⟩, htb⟩ := h
        simp only [Meaning.eval, ih.eval types l s o hl, type_pick]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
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
          | over why => rfl
          | value vs o1 =>
            simp only [Got.ints, Got.then]
            rw [entered_moves f.types f.parameters vs hpar, ih.run f.types f.answer f.body _ o1 hbody]
            cases Meaning.run c fs n f.body (entered f.parameters vs) o1 with
            | answered v o2 => cases v <;> simp [End.ints, Got.ints, hans]
            | _ => rfl
      | at_ t x i =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.each types .word i s o h.1 h.2, type_at]
        cases evalArgs c fs n i s o with
        | over why => rfl
        | value k w1 =>
          simp only [Got.ints, Got.then, values_moves, places_moves, load_moves]
          cases w1.load s t x ((valuesOf k).map c.place) <;> rfl
      | ref _ _ => rfl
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
          simp only [fits, Bool.and_eq_true, beq_iff_eq] at hfit
          simp only [Expr.safe, Bool.and_eq_true] at h
          have hr := fun s o => ih.args types more rest s o h.2 hfit.2
          have he := ih.eval types first s o h.1
          cases first with
          | ref t x =>
            simp only [Meaning.evalArgs, hr]
            cases evalArgs c fs n rest s o <;> rfl
          | _ =>
            simp only [Meaning.evalArgs, he]
            cases Meaning.eval c fs n _ s o with
            | over why => rfl
            | value x o1 =>
              simp only [Got.ints, Got.then, hr]
              cases evalArgs c fs n rest s o1 with
              | over why => rfl
              | value xs o2 => simp only [repAll, Arg.ints, hfit.1]
      | _ => cases parameters <;> simp [fits] at hfit
    · intro types t e s o h heach
      cases e with
      | none => rfl
      | arg first rest =>
        simp only [Expr.each, Bool.and_eq_true, beq_iff_eq] at heach
        simp only [Expr.safe, Bool.and_eq_true] at h
        have hr := fun s o => ih.each types t rest s o h.2 heach.2
        have he := ih.eval types first s o h.1
        cases first with
        | ref u x =>
          simp only [Meaning.evalArgs, hr]
          cases evalArgs c fs n rest s o <;> rfl
        | _ =>
          simp only [Meaning.evalArgs, he]
          cases Meaning.eval c fs n _ s o with
          | over why => rfl
          | value x o1 =>
            simp only [Got.ints, Got.then, hr]
            cases evalArgs c fs n rest s o1 with
            | over why => rfl
            | value xs o2 => simp only [List.map_cons, Arg.ints, heach.1]
      | _ => simp [Expr.each] at heach
    · intro types answer p s o h
      cases p with
      | done => rfl
      | set t x e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hx, ht⟩, he⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end]
          have hp := ints_put types s x (some v)
          rw [Option.map_some, hx] at hp
          rw [ht, hp]
          exact ih.run types answer rest _ o1 hr
      | bind t x e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hx, ht⟩, he⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end]
          have hp := ints_put types s x (some v)
          rw [Option.map_some, hx] at hp
          rw [ht, hp]
          exact ih.run types answer rest _ o1 hr
      | marks ws rest => exact ih.run types answer rest s o h
      | note b t rest => exact ih.run types answer rest s o h
      | declare t x rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run]
        rw [show (put (s.ints types) x none) = (put s x none).ints types from ints_put types s x none]
        exact ih.run types answer rest _ o h.2
      | update op x e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨hx, he⟩, hs⟩, hr⟩ := h
        have hx := beq_iff_eq.mp hx
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          have hi : (s.ints types).values x = (s.values x).map (rep .word) := by simp only [State.ints, hx]
          simp only [Got.ints, Got.end, hi]
          cases s.values x with
          | none => rfl
          | some u =>
            simp only [Option.map_some, Option.bind_some, side_moves op .word e u v hs]
            cases c.bin op .word u v with
            | none => rfl
            | some w =>
              have hp := ints_put types s x (some w)
              rw [Option.map_some, hx] at hp
              simp only [Option.map_some]
              rw [hp]
              exact ih.run types answer rest _ o1 hr
      | out e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, ih.eval types e s o h.1]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          exact ih.run types answer rest s ⟨o1.heap, o1.outputs ++ [.value (rep e.type v)]⟩ h.2
      | text t rest =>
        simp only [Program.safe] at h
        exact ih.run types answer rest s ⟨o.heap, o.outputs ++ [.text t]⟩ h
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
          | over why => rfl
          | value vs o1 =>
            simp only [Got.ints, Got.end]
            rw [entered_moves f.types f.parameters vs hpar, ih.run f.types f.answer f.body _ o1 hbody]
            cases Meaning.run c fs n f.body (entered f.parameters vs) o1 with
            | answered v o2 => exact ih.run types answer rest s o2 hr
            | ended s' o2 => exact ih.run types answer rest s o2 hr
            | _ => rfl
      | branch t yes no rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨ht, hy⟩, hn⟩, hr⟩ := h
        simp only [Meaning.run]
        rw [tested_moves types t s o (ih.eval types t s o ht)]
        cases (if t = .none then Got.value (Machine.flag c true) o else Meaning.eval c fs n t s o) with
        | over why => rfl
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
        | over why => rfl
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
      | for_ first t step body rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hf1, ht⟩, hs⟩, hb⟩, hr⟩ := h
        have hall : (Program.for_ .done t step body rest).safe fs types answer = true := by
          simp only [Program.safe, Bool.and_eq_true]
          exact ⟨⟨⟨⟨trivial, ht⟩, hs⟩, hb⟩, hr⟩
        simp only [Meaning.run]
        rw [ih.run types answer first s o hf1]
        cases Meaning.run c fs n first s o with
        | ended s1 o1 =>
          simp only [End.ints]
          rw [tested_moves types t s1 o1 (ih.eval types t s1 o1 ht)]
          cases (if t = .none then Got.value (Machine.flag c true) o1 else Meaning.eval c fs n t s1 o1) with
          | over why => rfl
          | value x o2 =>
            simp only [Got.ints, Got.end, holds_moves]
            cases c.holds x
            · simp only [Bool.false_eq_true, ite_false]
              exact ih.run types answer rest s1 o2 hr
            · simp only [ite_true]
              rw [ih.run types answer body s1 o2 hb]
              cases Meaning.run c fs n body s1 o2 with
              | ended s2 o3 =>
                simp only [End.ints]
                rw [ih.run types answer step s2 o3 hs]
                cases Meaning.run c fs n step s2 o3 with
                | ended s3 o4 => exact ih.run types answer _ s3 o4 hall
                | _ => rfl
              | turned s2 o3 =>
                simp only [End.ints]
                rw [ih.run types answer step s2 o3 hs]
                cases Meaning.run c fs n step s2 o3 with
                | ended s3 o4 => exact ih.run types answer _ s3 o4 hall
                | _ => rfl
              | stopped s2 o3 => exact ih.run types answer rest s2 o3 hr
              | _ => rfl
        | _ => rfl
      | ret e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨he, ha⟩, _⟩ := h
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 => simp [Got.ints, Got.end, End.ints, ha]
      | leave rest => rfl
      | stop rest => rfl
      | next rest => rfl
      | array t x sizes first rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hn, ht⟩, hf1⟩, hf2⟩, hr⟩ := h
        simp only [Meaning.run, ih.each types .int sizes s o hn ht]
        cases evalArgs c fs n sizes s o with
        | over why => rfl
        | value ns o1 =>
          simp only [Got.ints, Got.end, ih.each types t first s o1 hf1 hf2]
          cases evalArgs c fs n first s o1 with
          | over why => rfl
          | value vs o2 =>
            simp only [values_moves, sizes_moves]
            cases sized ((valuesOf ns).map (c.shown .int)) with
            | none => rfl
            | some sizes =>
              simp only [elements_moves]
              cases elements (c.num .word 0) (valuesOf vs) (sizes.foldl (· * ·) 1) with
              | none => rfl
              | some made =>
                simp only [Option.map_some]
                have hh : (⟨o2.ints.heap ++ [⟨t, sizes, made.map (Option.map (rep t))⟩], o2.ints.outputs⟩ : World Int) =
                    World.ints ⟨o2.heap ++ [⟨t, sizes, made⟩], o2.outputs⟩ := by simp [World.ints, Row.ints]
                have hl : o2.ints.heap.length = o2.heap.length := by simp [World.ints]
                rw [hh, hl, ints_putRef]
                exact ih.run types answer rest _ _ hr
      | store t x i e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hi, hw⟩, he⟩, ht⟩, hr⟩ := h
        have ht := beq_iff_eq.mp ht
        simp only [Meaning.run, ih.eval types e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end, ih.each types .word i s o1 hi hw]
          cases evalArgs c fs n i s o1 with
          | over why => rfl
          | value k o2 =>
            simp only [ht, values_moves, places_moves, save_moves]
            cases o2.save s t x ((valuesOf k).map c.place) v with
            | none => rfl
            | some o3 => exact ih.run types answer rest s o3 hr
      | clear t x b rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, num_moves t _ h.1, fill_moves]
        cases o.fill s t x (c.num t (spread t b)) with
        | none => rfl
        | some o1 => exact ih.run types answer rest s o1 h.2
      | quit e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, ih.eval types e s o h.1]
        cases Meaning.eval c fs n e s o <;> rfl
      | abort rest => rfl

/-! ## A whole source -/

/-- How a whole source ends: with its outputs and the status of the run, as a failure, with no value, or with no fuel
left. -/
def result {V : Type} : End V → Over
  | .ended _ w | .answered _ w | .stopped _ w | .turned _ w => .quit 0 w.outputs
  | .over why => why

/-- The result of a source after at most `fuel` steps. No variable has a value at the start. -/
def results {V : Type} (M : Machine V) (fuel : Nat) (source : Source) : Over :=
  result (run M source.functions fuel source.main ⟨fun _ => none, fun _ => none⟩ ⟨[], []⟩)

theorem same_outputs (source : Source) (h : source.safe = true) (fuel : Nat) :
    results python fuel source = results c fuel source := by
  simp only [Source.safe, Bool.and_eq_true, List.all_eq_true] at h
  have hz : (⟨fun _ => none, fun _ => none⟩ : State Int) = State.ints (typesOf source.main.sets) ⟨fun _ => none, fun _ => none⟩ := rfl
  have hw : (⟨[], []⟩ : World Int) = World.ints ⟨[], []⟩ := rfl
  unfold results
  rw [hz, hw, (moves source.functions h.1 fuel).run _ none source.main _ _ h.2]
  cases run c source.functions fuel source.main ⟨fun _ => none, fun _ => none⟩ ⟨[], []⟩ <;> rfl

end Lng.Meaning
