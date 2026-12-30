import LngProgram
import Lng.any
import Lng.relation

/-!
# A program has the same outputs in C and in Python

C holds each value in a cell of 64 places. The type of the value tells how many of its low places an operator reads, and
whether it reads them signed. No operator reads the other places. Python holds each value as an int, in the range of
its type. A machine gives the values and the operators of one language, and `run` is the same control for both.

A function takes an array as itself, and so the arrays lie in one heap. A run ends with its outputs and its status,
or as a failure, or it has no value, or it has no fuel left.

C gives no value to some steps, and here each of them has none. One is a signed result that does not fit, and one is a
quotient by 0. A count of a shift has none where it is not below the places of the word. An index past its own size and a
size below 1 have none. A read of a variable or an element with no value yet has none. No target gives a value where the
source has none.

* `plain_moves`, `signed_moves`, `shift_moves`: each operator of Python on two ints gives the int of the word that C gives,
  on 32 places and on 64.
* `cast_moves`: a value goes from each type to each other one as C takes it, by its value (C11 6.3.1.3).
* `relation_c`: where C gives an operator a value, that value is the relation of its anchor, read as the type reads it
  (`Lng/relation.lean`).
* `chart_c`, `chart_python`: the operators on `uint32_t` are the semantics of the two charts of `Lng/any.lean`.
* `moves`: each expression and each program of a safe source moves, for each state and each count of steps.
* `same_outputs`: a safe source ends the same way in C and in Python, with the same outputs.
-/

namespace Lng.Meaning

open LngProgram

/-! ## The machines -/

/-- The values of a language, its operators, the int that an output shows, and the place that an index gives. The operators
of `bin` take the type of their word and then that of the second one, since a count has a type of its own. `cast` takes the
type that it gives and then the one that it reads. -/
structure Machine (V : Type) where
  num : Ty → Int → V
  bin : Bin → Ty → Ty → V → V → Option V
  un : Un → Ty → V → Option V
  cast : Ty → Ty → V → V
  cmp : Cmp → Ty → V → V → Bool
  holds : Ty → V → Bool
  flag : Bool → V
  shown : Ty → V → Int
  place : V → Nat

/-- The int that a word of `n` places is. -/
def read {n : Nat} (signed : Bool) (x : BitVec n) : Int := if signed then x.toInt else (x.toNat : Int)

/-- The word of an int that a signed type of `n` places holds. C gives no value to a signed result that does not fit (C11 6.5
paragraph 5). -/
def fit (n : Nat) (v : Int) : Option (BitVec n) :=
  if -(2 ^ (n - 1) : Nat) ≤ v ∧ v < (2 ^ (n - 1) : Nat) then some (BitVec.ofInt n v) else none

/-- C on a type with no sign (C11 6.2.5 paragraph 9 and 6.5.5). -/
def cPlain {n : Nat} : Bin → BitVec n → BitVec n → Option (BitVec n)
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x / y)
  | .rem, x, y => if y = 0 then none else some (x % y)
  | .bitand, x, y => some (x &&& y)
  | .bitor, x, y => some (x ||| y)
  | .bitxor, x, y => some (x ^^^ y)
  | .shl, _, _ | .shr, _, _ => none

/-- C on a signed type (C11 6.5.5 and 6.5.6). A remainder has a value only where its quotient has one. -/
def cSigned {n : Nat} : Bin → BitVec n → BitVec n → Option (BitVec n)
  | .add, x, y => fit n (x.toInt + y.toInt)
  | .sub, x, y => fit n (x.toInt - y.toInt)
  | .mul, x, y => fit n (x.toInt * y.toInt)
  | .div, x, y => if y = 0 then none else fit n (x.toInt.tdiv y.toInt)
  | .rem, x, y => if y = 0 then none else (fit n (x.toInt.tdiv y.toInt)).map fun _ => x.srem y
  | .bitand, x, y => some (x &&& y)
  | .bitor, x, y => some (x ||| y)
  | .bitxor, x, y => some (x ^^^ y)
  | .shl, _, _ | .shr, _, _ => none

/-- C on a word and a count (C11 6.5.7). The count is below the places of the word, and a signed shift up has no value for a
word below 0. -/
def cShift {n : Nat} (up signed : Bool) (x : BitVec n) (count : Int) : Option (BitVec n) :=
  if 0 ≤ count ∧ count < n then
    match up, signed with
    | true, false => some (x <<< count.toNat)
    | true, true => if 0 ≤ x.toInt then fit n (x.toInt * 2 ^ count.toNat) else none
    | false, false => some (x >>> count.toNat)
    | false, true => some (x.sshiftRight count.toNat)
  else none

/-- A value of C. -/
abbrev Cell := BitVec 64

/-- The places of a cell that a type reads. -/
def low (t : Ty) (x : Cell) : BitVec t.places := x.setWidth t.places

def cell {n : Nat} (x : BitVec n) : Cell := x.setWidth 64

/-- The int that a cell is for its type. -/
def rep (t : Ty) (x : Cell) : Int := read t.signed (low t x)

def cBin (op : Bin) (t u : Ty) (x y : Cell) : Option Cell :=
  (if op.shifts then cShift (op == .shl) t.signed (low t x) (rep u y)
   else if t.signed then cSigned op (low t x) (low t y) else cPlain op (low t x) (low t y)).map cell

def cUn (op : Un) (t : Ty) (x : Cell) : Option Cell :=
  (match op with
   | .neg => if t.signed then fit t.places (-(low t x).toInt) else some (-low t x)
   | .not => some (~~~low t x)).map cell

def cCmp (op : Cmp) (t : Ty) (x y : Cell) : Bool :=
  let x := low t x
  let y := low t y
  match op with
  | .lt => if t.signed then x.slt y else x.ult y
  | .le => if t.signed then x.sle y else x.ule y
  | .gt => if t.signed then y.slt x else y.ult x
  | .ge => if t.signed then y.sle x else y.ule x
  | .eq => x == y
  | .ne => x != y

def c : Machine Cell where
  num := fun _ n => BitVec.ofInt 64 n
  bin := cBin
  un := cUn
  cast := fun _ u x => BitVec.ofInt 64 (rep u x)
  cmp := cCmp
  holds := fun t x => low t x != 0
  flag := fun b => if b then 1 else 0
  shown := rep
  place := fun x => (low .word x).toNat

/-- `x & 0xffffffff` of an int, or the same with the ones of 64 places. -/
def masked (n : Nat) (x : Int) : Int := ((BitVec.ofInt n x).toNat : Int)

/-- `ctypes.c_int32(x).value` of an int, or `ctypes.c_int64(x).value`: its low places, read signed. -/
def wrapped (n : Nat) (x : Int) : Int := (BitVec.ofInt n x).toInt

/-- `struct.unpack("i", struct.pack("i", x))[0]` of an int, or the same with "q". It is the int itself, and an error where
the places do not hold it. -/
def exact (n : Nat) (x : Int) : Option Int := if -(2 ^ (n - 1) : Nat) ≤ x ∧ x < (2 ^ (n - 1) : Nat) then some x else none

/-- Python on the ints of words with no sign (the Python reference, sections 6.6 to 6.9). -/
def pyPlain (n : Nat) : Bin → Int → Int → Option Int
  | .add, x, y => some (masked n (x + y))
  | .sub, x, y => some (masked n (x - y))
  | .mul, x, y => some (masked n (x * y))
  | .div, x, y => if y = 0 then none else some (Int.fdiv x y)
  | .rem, x, y => if y = 0 then none else some (Int.fmod x y)
  | .bitand, x, y => some ((x.toNat &&& y.toNat : Nat) : Int)
  | .bitor, x, y => some ((x.toNat ||| y.toNat : Nat) : Int)
  | .bitxor, x, y => some ((x.toNat ^^^ y.toNat : Nat) : Int)
  | .shl, _, _ | .shr, _, _ => none

/-- Python on the ints of signed words, in the forms of the signed tables. `&`, `|` and `^` read an int with its sign
repeated without end. Two ints of `n` places thus give the word operator on their words.

On 32 places `int(x / y)` is the quotient cut toward 0. The double of `x / y` is off by at most 2^-22 / |y|, since both ints
have 32 places. A quotient that is no whole number is at least 1 / |y| from the next one, and so the cut is exact.
`math.fmod` has no error, and it keeps the sign of the first int. On 64 places a double is not enough. There the forms use
`fractions.Fraction`, which has no error at any size, and `int` cuts it toward 0. -/
def pySigned (n : Nat) : Bin → Int → Int → Option Int
  | .add, x, y => exact n (x + y)
  | .sub, x, y => exact n (x - y)
  | .mul, x, y => exact n (x * y)
  | .div, x, y => if y = 0 then none else exact n (x.tdiv y)
  | .rem, x, y => if y = 0 then none else (exact n (x.tdiv y)).map fun _ => x.tmod y
  | .bitand, x, y => some (BitVec.ofInt n x &&& BitVec.ofInt n y).toInt
  | .bitor, x, y => some (BitVec.ofInt n x ||| BitVec.ofInt n y).toInt
  | .bitxor, x, y => some (BitVec.ofInt n x ^^^ BitVec.ofInt n y).toInt
  | .shl, _, _ | .shr, _, _ => none

/-- Python on an int and a count. `range(32).index(y)` is the count itself, and an error where the count is not in the
range. `range(2147483648).index(x)` stops at an int below 0. -/
def pyShift (n : Nat) (up signed : Bool) (x count : Int) : Option Int :=
  if 0 ≤ count ∧ count < n then
    match up, signed with
    | true, false => some (masked n (x * 2 ^ count.toNat))
    | true, true => if 0 ≤ x then exact n (x * 2 ^ count.toNat) else none
    | false, _ => some (Int.fdiv x (2 ^ count.toNat))
  else none

def pyBin (op : Bin) (t _u : Ty) (x y : Int) : Option Int :=
  if op.shifts then pyShift t.places (op == .shl) t.signed x y
  else if t.signed then pySigned t.places op x y else pyPlain t.places op x y

def pyUn (op : Un) (t : Ty) (x : Int) : Option Int :=
  match op with
  | .neg => if t.signed then exact t.places (-x) else some (masked t.places (-x))
  | .not => if t.signed then some (-x - 1) else some (masked t.places (-x - 1))

def pyCmp : Cmp → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)

def python : Machine Int where
  num := fun _ n => n
  bin := pyBin
  un := pyUn
  cast := fun t _ x => if t.signed then wrapped t.places x else masked t.places x
  cmp := fun op _ => pyCmp op
  holds := fun _ x => decide (x ≠ 0)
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

/-- What a run hands on from step to step: each array, the outputs, and the variables of the function that runs. A variable
with no value yet is none. -/
structure World (V : Type) where
  heap : List (Row V)
  outputs : List Output
  vars : String → Option V

/-- The place in the heap of each array of a function. -/
structure State where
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
  | ended (state : State) (world : World V)
  | answered (v : Option V) (world : World V)
  | stopped (state : State) (world : World V)
  | turned (state : State) (world : World V)
  | over (why : Over)

def put {V : Type} (w : World V) (x : String) (v : Option V) : World V := { w with vars := fun y => if y = x then v else w.vars y }

def putRef (s : State) (x : String) (r : Option Nat) : State := ⟨fun y => if y = x then r else s.refs y⟩

/-- The arrays with which a function starts: each parameter that is one, with its argument. -/
def entered {V : Type} (base : State) : List Parameter → List (Arg V) → State
  | p :: more, a :: as => match a with
    | .value _ => entered base more as
    | .ref r => if p.array then putRef (entered base more as) p.name r else entered base more as
  | _, _ => base

/-- The arrays outside the functions, which each function has. -/
def State.kept (fs : Source) (s : State) : State := ⟨fun x => if fs.statics.makes.contains x then s.refs x else none⟩

/-- The variables of `outer` with those that the functions share from `inner`. -/
def sharing {V : Type} (fs : Source) (inner outer : String → Option V) : String → Option V := fun x => if fs.shares x then inner x else outer x

/-- The variables with which a function starts: each parameter with its argument, and no value for each other name. -/
def filled {V : Type} : List Parameter → List (Arg V) → String → Option V
  | p :: more, a :: as => match a with
    | .value v => if p.array then filled more as else fun y => if y = p.name then some v else filled more as y
    | .ref _ => filled more as
  | _, _ => fun _ => none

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
def World.array {V : Type} (w : World V) (s : State) (x : String) : Option (Nat × Row V) :=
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
def World.load {V : Type} (w : World V) (s : State) (t : Ty) (x : String) (indexes : List Nat) : Option V :=
  match w.array s x with
  | some (_, a) => if a.type = t then (spot a.sizes indexes).bind fun i => (a.elements[i]?).join else none
  | none => none

/-- The world after one element takes the value `v`, where the array holds the type `t`. -/
def World.save {V : Type} (w : World V) (s : State) (t : Ty) (x : String) (indexes : List Nat) (v : V) : Option (World V) :=
  match w.array s x with
  | some (r, a) => if a.type = t then (spot a.sizes indexes).map fun i =>
      { w with heap := w.heap.set r ⟨a.type, a.sizes, a.elements.set i (some v)⟩ } else none
  | none => none

/-- The world after each element takes the value `v`, where the array holds the type `t`. -/
def World.fill {V : Type} (w : World V) (s : State) (t : Ty) (x : String) (v : V) : Option (World V) :=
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
def eval {V : Type} (M : Machine V) (fs : Source) : Nat → Expr → State → World V → Got V V
  | 0, _, _, _ => .over .unfinished
  | n + 1, e, s, w =>
    match e with
    | .var _ x => orUndefined (w.vars x) w
    | .length x => orUndefined ((w.array s x).bind fun a => (a.2.sizes.head?).map fun k => M.num .word ((k % 4294967296 : Nat) : Int)) w
    | .assign _ x e => (eval M fs n e s w).then fun v w => .value v (put w x (some v))
    | .post op t x =>
      match w.vars x with
      | none => .over .undefined
      | some u =>
        match M.bin op t t u (M.num t 1) with
        | some v => .value u (put w x (some v))
        | none => .over .undefined
    | .num t k => .value (M.num t k) w
    | .bin op t l r => (eval M fs n l s w).then fun x w => (eval M fs n r s w).then fun y w => orUndefined (M.bin op t r.type x y) w
    | .un op t l => (eval M fs n l s w).then fun x w => orUndefined (M.un op t x) w
    | .cast t l => (eval M fs n l s w).then fun x w => .value (M.cast t l.type x) w
    | .cmp op t l r => (eval M fs n l s w).then fun x w => (eval M fs n r s w).then fun y w => .value (M.flag (M.cmp op t x y)) w
    | .unless l => (eval M fs n l s w).then fun x w => .value (M.flag (!M.holds l.type x)) w
    | .both l r => (eval M fs n l s w).then fun x w =>
      if M.holds l.type x then (eval M fs n r s w).then fun y w => .value (M.flag (M.holds r.type y)) w else .value (M.flag false) w
    | .either l r => (eval M fs n l s w).then fun x w =>
      if M.holds l.type x then .value (M.flag true) w else (eval M fs n r s w).then fun y w => .value (M.flag (M.holds r.type y)) w
    | .pick _ t a b => (eval M fs n t s w).then fun x w => if M.holds t.type x then eval M fs n a s w else eval M fs n b s w
    | .at_ t x is => (evalArgs M fs n is s w).then fun is w => orUndefined (w.load s t x ((valuesOf is).map M.place)) w
    | .call _ f args =>
      match called fs.functions f with
      | none => .over .undefined
      | some f => (evalArgs M fs n args s w).then fun vs w =>
        match run M fs n f.body (entered (s.kept fs) f.parameters vs) { w with vars := sharing fs w.vars (filled f.parameters vs) } with
        | .answered (some v) after => .value v { after with vars := sharing fs after.vars w.vars }
        | .over why => .over why
        | _ => .over .undefined
    | .ref .. | .arg .. | .none => .over .undefined

/-- The arguments of a chain, from the first to the last. -/
def evalArgs {V : Type} (M : Machine V) (fs : Source) : Nat → Expr → State → World V → Got V (List (Arg V))
  | 0, _, _, _ => .over .unfinished
  | n + 1, e, s, w =>
    match e with
    | .none => .value [] w
    | .arg (.ref _ x) rest => (evalArgs M fs n rest s w).then fun xs w => .value (.ref (s.refs x) :: xs) w
    | .arg first rest => (eval M fs n first s w).then fun x w => (evalArgs M fs n rest s w).then fun xs w => .value (.value x :: xs) w
    | _ => .over .undefined

/-- The end of a program from the state `s` and the world `w`. -/
def run {V : Type} (M : Machine V) (fs : Source) : Nat → Program → State → World V → End V
  | 0, _, _, _ => .over .unfinished
  | n + 1, p, s, w =>
    match p with
    | .done => .ended s w
    | .marks _ rest | .note _ _ rest => run M fs n rest s w
    | .set _ x e rest | .bind _ x e rest => (eval M fs n e s w).end fun v w => run M fs n rest s (put w x (some v))
    | .declare _ x rest => run M fs n rest s (put w x none)
    | .update op x e rest => (eval M fs n e s w).end fun v w =>
      match (w.vars x).bind fun u => M.bin op .word e.type u v with
      | some v => run M fs n rest s (put w x (some v))
      | none => .over .undefined
    | .out e rest => (eval M fs n e s w).end fun v w => run M fs n rest s { w with outputs := w.outputs ++ [.value (M.shown e.type v)] }
    | .text t rest => run M fs n rest s { w with outputs := w.outputs ++ [.text t] }
    | .act f args rest =>
      match called fs.functions f with
      | none => .over .undefined
      | some f => (evalArgs M fs n args s w).end fun vs w =>
        match run M fs n f.body (entered (s.kept fs) f.parameters vs) { w with vars := sharing fs w.vars (filled f.parameters vs) } with
        | .answered _ after => run M fs n rest s { after with vars := sharing fs after.vars w.vars }
        | .ended _ after => run M fs n rest s { after with vars := sharing fs after.vars w.vars }
        | .over why => .over why
        | _ => .over .undefined
    | .branch t yes no rest => (if t = .none then Got.value (M.flag true) w else eval M fs n t s w).end fun x w =>
      match run M fs n (if M.holds t.type x then yes else no) s w with
      | .ended s w => run M fs n rest s w
      | other => other
    | .loop t body rest => (eval M fs n t s w).end fun x w =>
      if M.holds t.type x then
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
          if M.holds t.type x then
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

theorem places_two (t : Ty) : t.places = 32 ∨ t.places = 64 := by cases t <;> simp [Ty.places]

theorem low_cell (t : Ty) (x : BitVec t.places) : low t (cell x) = x := by
  unfold low cell
  rw [BitVec.setWidth_setWidth_of_le x (by cases t <;> decide), BitVec.setWidth_eq]

theorem rep_cell (t : Ty) (x : BitVec t.places) : rep t (cell x) = read t.signed x := by
  unfold rep
  rw [low_cell]

theorem low_ofInt (t : Ty) (v : Int) : low t (BitVec.ofInt 64 v) = BitVec.ofInt t.places v := by
  apply BitVec.eq_of_toNat_eq
  unfold low
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  rcases places_two t with h | h <;> rw [h] <;> omega

theorem ofInt_read {n : Nat} (s : Bool) (x : BitVec n) : BitVec.ofInt n (read s x) = x := by
  cases s
  · show BitVec.ofInt n ((x.toNat : Nat) : Int) = x
    rw [BitVec.ofInt_natCast]; simp
  · exact BitVec.ofInt_toInt

theorem read_inj {n : Nat} (s : Bool) (x y : BitVec n) : read s x = read s y ↔ x = y := by
  constructor
  · intro h
    rw [← ofInt_read s x, ← ofInt_read s y, h]
  · intro h; rw [h]

theorem read_zero {n : Nat} (s : Bool) (x : BitVec n) : read s x = 0 ↔ x = 0 := by
  have h : read s (0 : BitVec n) = 0 := by cases s <;> simp [read]
  rw [← read_inj s x 0, h]

theorem rep_num (t : Ty) (v : Int) : rep t (BitVec.ofInt 64 v) = read t.signed (BitVec.ofInt t.places v) := by
  unfold rep
  rw [low_ofInt]

theorem exact_fit (n : Nat) (hn : n = 32 ∨ n = 64) (v : Int) : exact n v = (fit n v).map (read true) := by
  unfold exact fit
  by_cases h : -(2 ^ (n - 1) : Nat) ≤ v ∧ v < (2 ^ (n - 1) : Nat)
  · simp only [h, and_self, ite_true, Option.map_some]
    congr 1
    show v = (BitVec.ofInt n v).toInt
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    rcases hn with hn | hn <;> subst hn <;> simp only [Nat.reduceSub, Nat.reducePow] at h ⊢ <;> omega
  · rw [if_neg h, if_neg h]; rfl

theorem masked_read {n : Nat} (v : Int) (x : BitVec n) (h : BitVec.ofInt n v = x) : masked n v = read false x := by
  unfold masked
  rw [h]
  rfl

/-- A word times a power of 2 is the word moved up. -/
theorem up_power {n : Nat} (s : Bool) (x : BitVec n) (k : Nat) : BitVec.ofInt n (read s x * 2 ^ k) = x <<< k := by
  have hp : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp
  rw [BitVec.ofInt_mul, ofInt_read, hp, BitVec.ofInt_natCast, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

theorem plain_moves {n : Nat} (op : Bin) (x y : BitVec n) (hs : op.shifts = false) :
    pyPlain n op (read false x) (read false y) = (cPlain op x y).map (read false) := by
  have hz := read_zero false y
  cases op
  case add => exact congrArg some (masked_read _ _ (by rw [BitVec.ofInt_add, ofInt_read, ofInt_read]))
  case sub => exact congrArg some (masked_read _ _ (by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ofInt_read, ofInt_read, ← BitVec.sub_eq_add_neg]))
  case mul => exact congrArg some (masked_read _ _ (by rw [BitVec.ofInt_mul, ofInt_read, ofInt_read]))
  case div =>
    by_cases hy : y = 0
    · simp [pyPlain, cPlain, hy, read]
    · have hi : ¬ read false y = 0 := fun h => hy (hz.mp h)
      simp only [pyPlain, cPlain, hy, hi, ite_false, Option.map_some]
      show some (Int.fdiv (x.toNat : Int) (y.toNat : Int)) = some (((x / y).toNat : Nat) : Int)
      rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_udiv]
  case rem =>
    by_cases hy : y = 0
    · simp [pyPlain, cPlain, hy, read]
    · have hi : ¬ read false y = 0 := fun h => hy (hz.mp h)
      simp only [pyPlain, cPlain, hy, hi, ite_false, Option.map_some]
      show some (Int.fmod (x.toNat : Int) (y.toNat : Int)) = some (((x % y).toNat : Nat) : Int)
      rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_emod, BitVec.toNat_umod]
  case bitand => simp [pyPlain, cPlain, read]
  case bitor => simp [pyPlain, cPlain, read]
  case bitxor => simp [pyPlain, cPlain, read]
  case shl => exact absurd hs (by decide)
  case shr => exact absurd hs (by decide)

theorem signed_moves {n : Nat} (hn : n = 32 ∨ n = 64) (op : Bin) (x y : BitVec n) (hs : op.shifts = false) :
    pySigned n op (read true x) (read true y) = (cSigned op x y).map (read true) := by
  have hz := read_zero true y
  have hx := ofInt_read true x
  have hw := ofInt_read true y
  cases op
  case add => exact exact_fit n hn _
  case sub => exact exact_fit n hn _
  case mul => exact exact_fit n hn _
  case div =>
    by_cases hy : y = 0
    · simp [pySigned, cSigned, hy, read]
    · have hi : ¬ read true y = 0 := fun h => hy (hz.mp h)
      simp only [pySigned, cSigned, hy, hi, ite_false]
      exact exact_fit n hn _
  case rem =>
    by_cases hy : y = 0
    · simp [pySigned, cSigned, hy, read]
    · have hi : ¬ read true y = 0 := fun h => hy (hz.mp h)
      simp only [pySigned, cSigned, hy, hi, ite_false, exact_fit n hn, Option.map_map]
      show Option.map _ (fit n (x.toInt.tdiv y.toInt)) = Option.map _ (fit n (x.toInt.tdiv y.toInt))
      congr 1
      funext _
      exact (BitVec.toInt_srem x y).symm
  case bitand => simp only [pySigned, hx, hw]; rfl
  case bitor => simp only [pySigned, hx, hw]; rfl
  case bitxor => simp only [pySigned, hx, hw]; rfl
  case shl => exact absurd hs (by decide)
  case shr => exact absurd hs (by decide)

/-- A shift moves with a count of any type, and it has no value in either language where the count is not below the places. -/
theorem shift_moves {n : Nat} (hn : n = 32 ∨ n = 64) (up s : Bool) (x : BitVec n) (count : Int) :
    pyShift n up s (read s x) count = (cShift up s x count).map (read s) := by
  unfold pyShift cShift
  by_cases h : 0 ≤ count ∧ count < n
  · simp only [h, and_self, ite_true]
    have hp : (2 : Int) ^ count.toNat = ((2 ^ count.toNat : Nat) : Int) := by simp
    cases up <;> cases s
    · show some (Int.fdiv (x.toNat : Int) (2 ^ count.toNat)) = some (((x >>> count.toNat).toNat : Nat) : Int)
      rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
    · show some (Int.fdiv x.toInt (2 ^ count.toNat)) = some (x.sshiftRight count.toNat).toInt
      rw [hp, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    · exact congrArg some (masked_read _ _ (up_power false x count.toNat))
    · show (if 0 ≤ x.toInt then exact n (x.toInt * 2 ^ count.toNat) else none) = _
      by_cases hx : 0 ≤ x.toInt
      · simp only [hx, ite_true]; exact exact_fit n hn _
      · simp [hx]
  · simp [h]

theorem bin_moves (op : Bin) (t u : Ty) (x y : Cell) (h : op.shifts = true ∨ u = t) :
    python.bin op t u (rep t x) (rep u y) = (c.bin op t u x y).map (rep t) := by
  show pyBin op t u (rep t x) (rep u y) = (cBin op t u x y).map (rep t)
  unfold pyBin cBin
  rw [Option.map_map, show rep t ∘ cell = read t.signed from funext (rep_cell t)]
  cases hs : op.shifts
  · have hu : u = t := by simpa [hs] using h
    subst hu
    simp only [Bool.false_eq_true, ite_false]
    cases hg : u.signed
    · simp only [Bool.false_eq_true, ite_false, rep, hg]
      exact plain_moves op _ _ hs
    · simp only [ite_true, rep, hg]
      exact signed_moves (places_two u) op _ _ hs
  · simp only [ite_true]
    exact shift_moves (places_two t) _ _ _ _

theorem not_plain {n : Nat} (hn : n = 32 ∨ n = 64) (x : BitVec n) : BitVec.ofInt n (-read false x - 1) = ~~~x := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_not]
  simp only [read, Bool.false_eq_true, ite_false]
  rcases hn with hn | hn <;> subst hn <;> omega

theorem not_signed {n : Nat} (hn : n = 32 ∨ n = 64) (x : BitVec n) : -x.toInt - 1 = (~~~x).toInt := by
  have hx := x.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
  rcases hn with hn | hn <;> subst hn <;> split <;> split <;> omega

theorem un_moves (op : Un) (t : Ty) (x : Cell) : python.un op t (rep t x) = (c.un op t x).map (rep t) := by
  show pyUn op t (rep t x) = (cUn op t x).map (rep t)
  unfold pyUn cUn
  rw [Option.map_map, show rep t ∘ cell = read t.signed from funext (rep_cell t)]
  cases op <;> cases hg : t.signed <;> simp only [Bool.false_eq_true, ite_false, ite_true, rep, hg]
  · exact congrArg some (masked_read _ _ (by rw [BitVec.ofInt_neg, ofInt_read]))
  · exact exact_fit _ (places_two t) _
  · exact congrArg some (masked_read _ _ (not_plain (places_two t) _))
  · exact congrArg some (not_signed (places_two t) _)

theorem cast_moves (t u : Ty) (x : Cell) : python.cast t u (rep u x) = rep t (c.cast t u x) := by
  show (if t.signed then wrapped t.places (rep u x) else masked t.places (rep u x)) = rep t (BitVec.ofInt 64 (rep u x))
  rw [rep_num]
  cases t.signed <;> rfl

theorem cmp_moves (op : Cmp) (t : Ty) (x y : Cell) : python.cmp op t (rep t x) (rep t y) = c.cmp op t x y := by
  have hi : rep t x = rep t y ↔ low t x = low t y := read_inj t.signed _ _
  cases op
  case eq =>
    show decide (rep t x = rep t y) = (low t x == low t y)
    by_cases h : low t x = low t y
    · simp [h, hi]
    · simp [h, hi]
  case ne =>
    show decide (rep t x ≠ rep t y) = (low t x != low t y)
    by_cases h : low t x = low t y
    · simp [h, hi]
    · simp [h, hi]
  all_goals
    cases hg : t.signed
    · simp [python, c, pyCmp, cCmp, rep, read, hg, BitVec.ult, BitVec.ule]
    · simp [python, c, pyCmp, cCmp, rep, read, hg, BitVec.slt, BitVec.sle]

theorem holds_moves (t : Ty) (x : Cell) : python.holds t (rep t x) = c.holds t x := by
  have hz : rep t x = 0 ↔ low t x = 0 := read_zero t.signed _
  show decide (rep t x ≠ 0) = (low t x != 0)
  by_cases h : low t x = 0
  · simp [h, hz]
  · simp only [ne_eq, hz, h, not_false_eq_true, decide_true]
    exact (bne_iff_ne.mpr h).symm

theorem flag_moves (t : Ty) (b : Bool) : Machine.flag python b = rep t (Machine.flag c b) := by
  cases t <;> cases b <;> rfl

theorem num_moves (t : Ty) (n : Int) (h : inRange t n = true) : python.num t n = rep t (c.num t n) := by
  show n = rep t (BitVec.ofInt 64 n)
  rw [rep_num]
  cases t <;> simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [Ty.signed, Ty.places, read, Bool.false_eq_true, ite_false, ite_true]
  · rw [BitVec.toNat_ofInt]; omega
  · rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  · rw [BitVec.toNat_ofInt]; omega
  · rw [BitVec.toInt_ofInt, Int.bmod_def]; omega

/-! ## The operators here are those of the atlas -/

/-- The anchor of each operator. -/
def anchor : Bin → String
  | .add => "add" | .sub => "take" | .mul => "product" | .div => "quotient" | .rem => "remainder" | .bitand => "both"
  | .bitor => "either" | .bitxor => "differ" | .shl => "up" | .shr => "down"

theorem fit_word {n : Nat} (v : Int) (z : BitVec n) (h : fit n v = some z) : z = BitVec.ofInt n v := by
  unfold fit at h
  split at h
  · exact (Option.some.inj h).symm
  · simp at h

theorem relation_plain {n : Nat} (op : Bin) (x y z : BitVec n) (h : cPlain op x y = some z) :
    Lng.Relation.relation false (anchor op) x y = some z := by
  cases op <;> first | exact h | simp [cPlain] at h

theorem relation_signed {n : Nat} (op : Bin) (x y z : BitVec n) (h : cSigned op x y = some z) :
    Lng.Relation.relation true (anchor op) x y = some z := by
  have hx : BitVec.ofInt n x.toInt = x := BitVec.ofInt_toInt
  have hw : BitVec.ofInt n y.toInt = y := BitVec.ofInt_toInt
  cases op
  case add => rw [fit_word _ z h, BitVec.ofInt_add, hx, hw]; rfl
  case sub => rw [fit_word _ z h, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, hx, hw, ← BitVec.sub_eq_add_neg]; rfl
  case mul => rw [fit_word _ z h, BitVec.ofInt_mul, hx, hw]; rfl
  case div =>
    simp only [cSigned] at h
    by_cases hy : y = 0
    · simp [hy] at h
    · simp only [hy, ite_false] at h
      have hd : z = x.sdiv y := by
        rw [fit_word _ z h]
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
      simp only [anchor, Lng.Relation.relation, hd, hy, ite_false, ite_true]
  case rem =>
    simp only [cSigned] at h
    by_cases hy : y = 0
    · simp [hy] at h
    · simp only [hy, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hd⟩ := h
      simp only [anchor, Lng.Relation.relation, hd, hy, ite_false, ite_true]
  case shl => simp [cSigned] at h
  case shr => simp [cSigned] at h
  all_goals exact h

/-- The count of a shift, where it is below the places of the word, is the count that the relation reads. -/
theorem count_read {n : Nat} (hn : n = 32 ∨ n = 64) (s : Bool) (y : BitVec n) (h : 0 ≤ read s y ∧ read s y < n) :
    (read s y).toNat = Lng.Relation.count y := by
  have hy := y.isLt
  unfold Lng.Relation.count
  cases s
  · simp only [read, Bool.false_eq_true, ite_false] at h ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    simp
  · simp only [read, ite_true] at h ⊢
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    rcases hn with hn | hn <;> subst hn <;> split at h <;> rename_i hc <;> simp only [hc, ite_true, ite_false] <;> omega

/-- Where C gives an operator a value, that value is the relation of its anchor, on the places of the type and with its
sign. -/
theorem relation_c (op : Bin) (t : Ty) (x y z : Cell) (h : c.bin op t t x y = some z) :
    Lng.Relation.relation t.signed (anchor op) (low t x) (low t y) = some (low t z) := by
  have h : cBin op t t x y = some z := h
  unfold cBin at h
  obtain ⟨w, hw, hz⟩ := Option.map_eq_some_iff.mp h
  rw [← hz, low_cell]
  cases hs : op.shifts
  · simp only [hs, Bool.false_eq_true, ite_false] at hw
    cases hg : t.signed
    · simp only [hg, Bool.false_eq_true, ite_false] at hw
      exact relation_plain op _ _ w hw
    · simp only [hg, ite_true] at hw
      exact relation_signed op _ _ w hw
  · simp only [hs, ite_true, cShift] at hw
    split at hw
    · rename_i hc
      have hk := count_read (places_two t) t.signed (low t y) hc
      have hk : (rep t y).toNat = Lng.Relation.count (low t y) := hk
      rw [hk] at hw
      cases op <;> first | exact absurd hs (by decide) | skip
      all_goals cases hg : t.signed <;> rw [hg] at hw
      · exact hw
      · simp only [show (Bin.shl == Bin.shl) = true from rfl] at hw
        split at hw
        · have hu := up_power true (low t x) (Lng.Relation.count (low t y))
          rw [fit_word _ w hw]
          exact congrArg some hu.symm
        · simp at hw
      · exact hw
      · exact hw
    · simp at hw

theorem chart_c (op : Bin) (x y : Cell) (h : op.shifts = true → (low .word y).toNat < 32) :
    (Lng.Any.c.sem op.word (low .word x) (low .word y)).map cell = c.bin op .word .word x y := by
  have hr (hs : op.shifts = true) : 0 ≤ rep .word y ∧ rep .word y < (Ty.places .word : Nat) := by
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (h hs)⟩
  cases op
  case shl =>
    show _ = cBin .shl .word .word x y
    simp only [cBin, Bin.shifts, cShift, hr rfl, and_self, ite_true]
    rfl
  case shr =>
    show _ = cBin .shr .word .word x y
    simp only [cBin, Bin.shifts, cShift, hr rfl, and_self, ite_true]
    rfl
  all_goals rfl

theorem chart_python (op : Bin) (x y : Cell) (h : op.shifts = true → (low .word y).toNat < 32) :
    ((Lng.Any.python.sem op.word (low .word x) (low .word y)).map cell).map (rep .word) =
      python.bin op .word .word (rep .word x) (rep .word y) := by
  have hm : op.word ∈ Lng.Any.shared := by cases op <;> decide
  have hd : Lng.Any.domain op.word (low .word y) := by
    intro hs
    apply h
    cases op <;> first | rfl | exact absurd hs (by decide)
  rw [bin_moves op .word .word x y (Or.inr rfl), ← chart_c op x y h]
  exact congrArg (fun o => Option.map (rep .word) (Option.map cell o)) (Lng.Any.lift Lng.Any.python Lng.Any.c _ _ hm hm rfl _ _ hd hd)

/-! ## Each safe source moves -/

def Row.ints (a : Row Cell) : Row Int := ⟨a.type, a.sizes, a.elements.map (Option.map (rep a.type))⟩

/-- The world of Python that holds the ints of a world of C. Each array has the type of its elements, and each variable has
the type of its name. -/
def World.ints (types : Types) (w : World Cell) : World Int := ⟨w.heap.map Row.ints, w.outputs, fun x => (w.vars x).map (rep (types x))⟩

def Arg.ints (t : Ty) : Arg Cell → Arg Int
  | .value v => .value (rep t v)
  | .ref r => .ref r

/-- The ints of the arguments, each read by the type of its parameter. -/
def repAll : List Parameter → List (Arg Cell) → List (Arg Int)
  | p :: more, a :: as => a.ints p.type :: repAll more as
  | _, _ => []

def Got.ints {W U : Type} (types : Types) (f : W → U) : Got Cell W → Got Int U
  | .value v w => .value (f v) (w.ints types)
  | .over why => .over why

def End.ints (types : Types) (answer : Option Ty) : End Cell → End Int
  | .ended s w => .ended s (w.ints types)
  | .answered v w => .answered (v.map (rep (answer.getD .word))) (w.ints types)
  | .stopped s w => .stopped s (w.ints types)
  | .turned s w => .turned s (w.ints types)
  | .over why => .over why

theorem ints_put (types : Types) (w : World Cell) (x : String) (v : Option Cell) :
    put (w.ints types) x (v.map (rep (types x))) = (put w x v).ints types := by
  unfold put World.ints
  congr 1
  funext y
  by_cases h : y = x <;> simp [h]

theorem ints_vars (types : Types) (w : World Cell) (x : String) : (w.ints types).vars x = (w.vars x).map (rep (types x)) := rfl

/-- 1 where the types of a function agree with those of the variables that the functions share. -/
def Agree (fs : Source) (types : Types) : Prop := ∀ x, fs.shares x = true → types x = typesOf fs.shared x

/-- The world after a call has the variables of the caller again, and those that the functions share as the call left them. -/
theorem ints_back (fs : Source) (types other : Types) (ht : Agree fs types) (ho : Agree fs other) (w after : World Cell) :
    ({ after.ints other with vars := sharing fs (after.ints other).vars (w.ints types).vars } : World Int) =
      ({ after with vars := sharing fs after.vars w.vars } : World Cell).ints types := by
  unfold sharing World.ints
  simp only [World.mk.injEq, true_and]
  funext x
  by_cases h : fs.shares x = true
  · simp [h, ht x h, ho x h]
  · simp [h]

theorem places_moves (vs : List Cell) : (vs.map (rep .word)).map python.place = vs.map c.place := by
  rw [List.map_map]
  congr 1

theorem array_moves (types : Types) (w : World Cell) (s : State) (x : String) :
    (w.ints types).array s x = (w.array s x).map fun a => (a.1, a.2.ints) := by
  unfold World.array World.ints
  cases s.refs x with
  | none => rfl
  | some r =>
    simp only [List.getElem?_map]
    cases w.heap[r]? <;> rfl

theorem load_moves (types : Types) (w : World Cell) (s : State) (t : Ty) (x : String) (is : List Nat) :
    (w.ints types).load s t x is = (w.load s t x is).map (rep t) := by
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

theorem save_moves (types : Types) (w : World Cell) (s : State) (t : Ty) (x : String) (is : List Nat) (v : Cell) :
    (w.ints types).save s t x is (rep t v) = (w.save s t x is v).map (World.ints types) := by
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

theorem fill_moves (types : Types) (w : World Cell) (s : State) (t : Ty) (x : String) (v : Cell) :
    (w.ints types).fill s t x (rep t v) = (w.fill s t x v).map (World.ints types) := by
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

theorem values_moves (t : Ty) : ∀ as : List (Arg Cell), valuesOf (as.map (Arg.ints t)) = (valuesOf as).map (rep t)
  | [] => rfl
  | .value v :: more => by simp [valuesOf, Arg.ints, values_moves t more]
  | .ref r :: more => by simp [valuesOf, Arg.ints, values_moves t more]

theorem zero_rep (t : Ty) : python.num .word 0 = rep t (c.num .word 0) := by
  exact num_moves t 0 (by cases t <;> decide)

theorem sizes_moves (vs : List Cell) : (vs.map (rep .int)).map (python.shown .int) = vs.map (c.shown .int) := by
  rw [List.map_map]
  congr 1

theorem elements_moves (t : Ty) (vs : List Cell) (n : Nat) :
    elements (python.num .word 0) (vs.map (rep t)) n = (elements (c.num .word 0) vs n).map (List.map (Option.map (rep t))) := by
  unfold elements
  rw [List.length_map]
  by_cases h : vs.length ≤ n
  · simp only [h, ite_true, Option.map_some, zero_rep t]
    cases vs with
    | nil => simp
    | cons v more => simp
  · simp [h]

theorem entered_moves (base : State) : ∀ (parameters : List Parameter) (vs : List (Arg Cell)),
    entered base parameters (repAll parameters vs) = entered base parameters vs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: more, a :: as => by
    have ih := entered_moves base more as
    cases a with
    | ref r => simp only [repAll, Arg.ints, entered, ih]
    | value v => simp only [repAll, Arg.ints, entered, ih]

theorem filled_moves (types : Types) :
    ∀ (parameters : List Parameter) (vs : List (Arg Cell)), (∀ p ∈ parameters, p.array = true ∨ types p.name = p.type) →
      filled parameters (repAll parameters vs) = fun x => (filled parameters vs x).map (rep (types x))
  | [], vs, _ => rfl
  | p :: more, [], _ => rfl
  | p :: more, a :: as, h => by
    have ih := filled_moves types more as (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self ..)
    cases a with
    | ref r => simp only [repAll, Arg.ints, filled, ih]
    | value v =>
      simp only [repAll, Arg.ints, filled]
      cases ha : p.array
      · have ht : types p.name = p.type := by simpa [ha] using hp
        simp only [Bool.false_eq_true, ite_false]
        funext y
        by_cases hy : y = p.name
        · simp [hy, ht]
        · simp [hy, ih]
      · simpa using ih

/-- The world in which a function starts. -/
theorem started_moves (fs : Source) (types other : Types) (ht : Agree fs types) (ho : Agree fs other) (parameters : List Parameter)
    (vs : List (Arg Cell)) (w : World Cell) (h : ∀ p ∈ parameters, p.array = true ∨ other p.name = p.type) :
    ({ w.ints types with vars := sharing fs (w.ints types).vars (filled parameters (repAll parameters vs)) } : World Int) =
      ({ w with vars := sharing fs w.vars (filled parameters vs) } : World Cell).ints other := by
  rw [filled_moves other parameters vs h]
  unfold sharing World.ints
  simp only [World.mk.injEq, true_and]
  funext x
  by_cases hx : fs.shares x = true
  · simp [hx, ht x hx, ho x hx]
  · simp [hx]

/-- The value of a count that `below` holds is below the limit. -/
theorem below_moves (limit : Nat) (hl : limit ≤ 64) (fs : Source) :
    ∀ (e : Expr), below limit e = true → ∀ (n : Nat) (s : State) (o o' : World Cell) (v : Cell),
      eval c fs n e s o = .value v o' → (low e.type v).toNat < limit := by
  have constant (t : Ty) (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ limit) : (low t (BitVec.ofInt 64 k)).toNat = k.toNat := by
    rw [low_ofInt, BitVec.toNat_ofInt]
    rcases places_two t with h | h <;> rw [h] <;> omega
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
      show (low t (BitVec.ofInt 64 k)).toNat < limit
      rw [constant t k h.1 (by omega)]
      omega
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
          have number (u : Ty) (k : Int) (hr : r = .num u k) : y = BitVec.ofInt 64 k := by
            subst hr
            cases n with
            | zero => simp [eval] at hy
            | succ n =>
              simp only [eval, Got.value.injEq] at hy
              exact hy.1.symm
          show (low t v).toNat < limit
          unfold below at h
          split at h
          · simp_all
          · rename_i u l' u' k heq
            injection heq with e1 e2 e3 e4
            subst e1; subst e2; subst e3
            have hv' : v = cell (low t x &&& low t y) := by
              have : c.bin .bitand t r.type x y = some (cell (low t x &&& low t y)) := by
                show cBin .bitand t r.type x y = _
                unfold cBin
                cases t.signed <;> rfl
              rw [this] at hv
              simp only [orUndefined, Got.value.injEq] at hv
              exact hv.1.symm
            rw [hv', low_cell, BitVec.toNat_and]
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            rcases h with h | h
            · refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
              rw [number u' k e4, constant t k h.1 (by omega)]
              omega
            · have hb := ihl h.2 n s o o1 x hx
              rw [h.1] at hb
              exact Nat.lt_of_le_of_lt Nat.and_le_left hb
          · rename_i u l' u' k heq
            injection heq with e1 e2 e3 e4
            subst e1; subst e2; subst e3
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
            obtain ⟨⟨hg, h0⟩, h1⟩ := h
            have hyk : (low t y).toNat = k.toNat := by rw [number u' k e4, constant t k (by omega) h1]
            have hv : orUndefined (cBin .rem t r.type x y) o2 = .value v o' := hv
            simp only [cBin, Bin.shifts, hg, cPlain, Bool.false_eq_true, ite_false, show (Bin.rem == Bin.shl || Bin.rem == Bin.shr) = false from rfl] at hv
            split at hv
            · simp [orUndefined] at hv
            · simp only [Option.map_some, orUndefined, Got.value.injEq] at hv
              rw [← hv.1, low_cell, BitVec.toNat_umod, hyk]
              exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
          · simp at h
  | _ => intro h; simp [below] at h

/-- An operator moves with a count of either type, and with two words of one type. -/
theorem side_moves (op : Bin) (t : Ty) (r : Expr)
    (x y : Cell) (h : (op.shifts || r.type == t) = true) :
    python.bin op t r.type (rep t x) (rep r.type y) = (c.bin op t r.type x y).map (rep t) := by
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
structure Moves (fs : Source) (n : Nat) : Prop where
  eval : ∀ (types : Types) (_ : Agree fs types) (e : Expr) (s : State) (w : World Cell), e.safe fs.functions types = true →
    eval python fs n e s (w.ints types) = (eval c fs n e s w).ints types (rep e.type)
  args : ∀ (types : Types) (_ : Agree fs types) (parameters : List Parameter) (e : Expr) (s : State) (w : World Cell),
    e.safe fs.functions types = true → fits parameters e = true →
    evalArgs python fs n e s (w.ints types) = (evalArgs c fs n e s w).ints types (repAll parameters)
  each : ∀ (types : Types) (_ : Agree fs types) (t : Ty) (e : Expr) (s : State) (w : World Cell),
    e.safe fs.functions types = true → e.each t = true →
    evalArgs python fs n e s (w.ints types) = (evalArgs c fs n e s w).ints types (List.map (Arg.ints t))
  run : ∀ (types : Types) (_ : Agree fs types) (answer : Option Ty) (p : Program) (s : State) (w : World Cell),
    p.safe fs.functions types answer = true → run python fs n p s (w.ints types) = (run c fs n p s w).ints types answer

theorem lookup_first (x : String) : ∀ (first rest : List (String × Ty)), (first.any (·.1 == x)) = true →
    (first ++ rest).lookup x = first.lookup x
  | [], _, h => by simp at h
  | (y, t) :: more, rest, h => by
    by_cases hy : x = y
    · simp [List.lookup, hy]
    · have hn : (x == y) = false := by simpa using hy
      have hm : (more.any (·.1 == x)) = true := by
        have hy' : (y == x) = false := by simpa using fun e => hy e.symm
        simpa [List.any_cons, hy'] using h
      simp only [List.cons_append, List.lookup, hn]
      exact lookup_first x more rest hm

theorem agree_first (fs : Source) (rest : List (String × Ty)) : Agree fs (typesOf (fs.shared ++ rest)) := by
  intro x hx
  unfold typesOf
  rw [lookup_first x fs.shared rest hx]

theorem agree_function (fs : Source) (f : Function) : Agree fs (f.types fs) := by
  unfold Function.types
  rw [List.append_assoc]
  exact agree_first fs _

theorem called_safe (fs : Source) (hf : ∀ f ∈ fs.functions, f.safe fs = true) (name : String) (f : Function)
    (h : called fs.functions name = some f) :
    (∀ p ∈ f.parameters, p.array = true ∨ f.types fs p.name = p.type) ∧ f.body.safe fs.functions (f.types fs) f.answer = true := by
  have hm := hf f (List.mem_of_find?_eq_some h)
  simp only [Function.safe, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  exact hm

/-- A test moves, and one that is not there holds in both languages. -/
theorem tested_moves {fs : Source} {n : Nat} (types : Types) (t : Expr) (s : State) (w : World Cell)
    (h : eval python fs n t s (w.ints types) = (eval c fs n t s w).ints types (rep t.type)) :
    (if t = .none then Got.value (Machine.flag python true) (w.ints types) else eval python fs n t s (w.ints types)) =
      (if t = .none then Got.value (Machine.flag c true) w else eval c fs n t s w).ints types (rep t.type) := by
  by_cases hn : t = .none
  · simp only [hn, ite_true, Got.ints]
    exact congrArg (fun v => Got.value v (w.ints types)) (flag_moves _ true)
  · simp only [hn, ite_false]
    exact h

theorem moves (fs : Source) (hf : ∀ f ∈ fs.functions, f.safe fs = true) : ∀ n, Moves fs n := by
  intro n
  induction n with
  | zero => constructor <;> intros <;> simp [Meaning.eval, Meaning.evalArgs, Meaning.run, Got.ints, End.ints]
  | succ n ih =>
    constructor
    · intro types hg e s o h
      cases e with
      | var t x =>
        simp only [Expr.safe, beq_iff_eq] at h
        simp only [Meaning.eval, type_var, ints_vars, h]
        cases o.vars x <;> rfl
      | length x =>
        simp only [Meaning.eval, array_moves]
        cases o.array s x with
        | none => rfl
        | some a =>
          simp only [Option.map_some, Option.bind_some, Row.ints]
          cases a.2.sizes.head? with
          | none => rfl
          | some k =>
            have hk : python.num .word ((k % 4294967296 : Nat) : Int) = rep .word (c.num .word ((k % 4294967296 : Nat) : Int)) :=
              num_moves .word _ (by simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]; omega)
            simp only [Option.map_some, hk]
            rfl
      | assign t x e =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hx, ht⟩, he⟩ := h
        simp only [Meaning.eval, ih.eval types hg e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.then, ht]
          have hp := ints_put types o1 x (some v)
          rw [Option.map_some, hx] at hp
          rw [hp]
          rfl
      | post op t x =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hx, _⟩ := h
        have hone : python.num t 1 = rep t (c.num t 1) := num_moves t 1 (by cases t <;> decide)
        simp only [Meaning.eval, ints_vars, hx]
        cases o.vars x with
        | none => rfl
        | some u =>
          simp only [Option.map_some, hone, bin_moves op t t u (c.num t 1) (Or.inr rfl)]
          cases c.bin op t t u (c.num t 1) with
          | none => rfl
          | some v =>
            have hp := ints_put types o x (some v)
            rw [Option.map_some, hx] at hp
            simp only [Option.map_some]
            rw [hp]
            rfl
      | num t k =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, Got.ints, type_num, num_moves t k h]
      | bin op t l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨hl, hr⟩, ht⟩, hs⟩ := h
        have ht := beq_iff_eq.mp ht
        simp only [Meaning.eval, ih.eval types hg l s o hl, type_bin]
        cases hx : Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, ih.eval types hg r s o1 hr]
          cases Meaning.eval c fs n r s o1 with
          | over why => rfl
          | value y o2 =>
            simp only [Got.ints, ht, side_moves op t r x y hs]
            cases c.bin op t r.type x y <;> rfl
      | un op t l =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        simp only [Meaning.eval, ih.eval types hg l s o h.1, type_un]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, h.2, un_moves]
          cases c.un op t x <;> rfl
      | cast t l =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, ih.eval types hg l s o h, type_cast]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 => simp only [Got.ints, Got.then, cast_moves]
      | cmp op t l r =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hl, hr⟩, ht⟩, hu⟩ := h
        simp only [Meaning.eval, ih.eval types hg l s o hl, type_cmp]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, ih.eval types hg r s o1 hr]
          cases Meaning.eval c fs n r s o1 with
          | over why => rfl
          | value y o2 => simp only [Got.ints, ht, hu, cmp_moves, flag_moves .int]
      | «unless» l =>
        simp only [Expr.safe] at h
        simp only [Meaning.eval, ih.eval types hg l s o h, type_unless]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 => simp only [Got.ints, Got.then, holds_moves, flag_moves .int]
      | both l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.eval types hg l s o h.1, type_both]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types hg r s o1 h.2]
          cases c.holds l.type x
          · simp only [Bool.false_eq_true, ite_false, flag_moves .int]
          · simp only [ite_true]
            cases Meaning.eval c fs n r s o1 with
            | over why => rfl
            | value y o2 => simp only [Got.ints, holds_moves, flag_moves .int]
      | either l r =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.eval types hg l s o h.1, type_either]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types hg r s o1 h.2]
          cases c.holds l.type x
          · simp only [Bool.false_eq_true, ite_false]
            cases Meaning.eval c fs n r s o1 with
            | over why => rfl
            | value y o2 => simp only [Got.ints, holds_moves, flag_moves .int]
          · simp only [ite_true, flag_moves .int]
      | pick t l a b =>
        simp only [Expr.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hl, ha⟩, hb⟩, hta⟩, htb⟩ := h
        simp only [Meaning.eval, ih.eval types hg l s o hl, type_pick]
        cases Meaning.eval c fs n l s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.then, holds_moves, ih.eval types hg a s o1 ha, ih.eval types hg b s o1 hb, hta, htb]
          cases c.holds l.type x <;> simp [Got.ints]
      | call t f a =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        obtain ⟨ha, hf'⟩ := h
        simp only [Meaning.eval, type_call]
        cases hc : called fs.functions f with
        | none => rfl
        | some f =>
          simp only [hc, Bool.and_eq_true, beq_iff_eq] at hf'
          obtain ⟨hfit, hans⟩ := hf'
          obtain ⟨hpar, hbody⟩ := called_safe fs hf _ f hc
          simp only [ih.args types hg f.parameters a s o ha hfit]
          cases evalArgs c fs n a s o with
          | over why => rfl
          | value vs o1 =>
            simp only [Got.ints, Got.then]
            rw [entered_moves, started_moves fs types (f.types fs) hg (agree_function fs f) f.parameters vs o1 hpar,
              ih.run (f.types fs) (agree_function fs f) f.answer f.body _ _ hbody]
            cases Meaning.run c fs n f.body (entered (s.kept fs) f.parameters vs) { o1 with vars := sharing fs o1.vars (filled f.parameters vs) } with
            | answered v o2 =>
              cases v with
              | none => rfl
              | some v =>
                simp only [End.ints, Got.ints, hans, Option.map_some, Option.getD_some]
                rw [ints_back fs types (f.types fs) hg (agree_function fs f)]
            | _ => rfl
      | at_ t x i =>
        simp only [Expr.safe, Bool.and_eq_true] at h
        simp only [Meaning.eval, ih.each types hg .word i s o h.1 h.2, type_at]
        cases evalArgs c fs n i s o with
        | over why => rfl
        | value k w1 =>
          simp only [Got.ints, Got.then, values_moves, places_moves, load_moves]
          cases w1.load s t x ((valuesOf k).map c.place) <;> rfl
      | ref _ _ => rfl
      | arg _ _ => rfl
      | none => rfl
    · intro types hg parameters e s o h hfit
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
          have hr := fun s o => ih.args types hg more rest s o h.2 hfit.2
          have he := ih.eval types hg first s o h.1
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
    · intro types hg t e s o h heach
      cases e with
      | none => rfl
      | arg first rest =>
        simp only [Expr.each, Bool.and_eq_true, beq_iff_eq] at heach
        simp only [Expr.safe, Bool.and_eq_true] at h
        have hr := fun s o => ih.each types hg t rest s o h.2 heach.2
        have he := ih.eval types hg first s o h.1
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
    · intro types hg answer p s o h
      cases p with
      | done => rfl
      | set t x e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hx, ht⟩, he⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types hg e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end]
          have hp := ints_put types o1 x (some v)
          rw [Option.map_some, hx] at hp
          rw [ht, hp]
          exact ih.run types hg answer rest s _ hr
      | bind t x e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hx, ht⟩, he⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types hg e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end]
          have hp := ints_put types o1 x (some v)
          rw [Option.map_some, hx] at hp
          rw [ht, hp]
          exact ih.run types hg answer rest s _ hr
      | marks ws rest => exact ih.run types hg answer rest s o h
      | note b t rest => exact ih.run types hg answer rest s o h
      | declare t x rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run]
        rw [show put (o.ints types) x none = (put o x none).ints types from ints_put types o x none]
        exact ih.run types hg answer rest s _ h.2
      | update op x e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨hx, he⟩, hs⟩, hr⟩ := h
        have hx := beq_iff_eq.mp hx
        simp only [Meaning.run, ih.eval types hg e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end, ints_vars, hx]
          cases o1.vars x with
          | none => rfl
          | some u =>
            simp only [Option.map_some, Option.bind_some, side_moves op .word e u v hs]
            cases c.bin op .word e.type u v with
            | none => rfl
            | some w =>
              have hp := ints_put types o1 x (some w)
              rw [Option.map_some, hx] at hp
              simp only [Option.map_some]
              rw [hp]
              exact ih.run types hg answer rest s _ hr
      | out e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, ih.eval types hg e s o h.1]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          exact ih.run types hg answer rest s ⟨o1.heap, o1.outputs ++ [.value (rep e.type v)], o1.vars⟩ h.2
      | text t rest =>
        simp only [Program.safe] at h
        exact ih.run types hg answer rest s ⟨o.heap, o.outputs ++ [.text t], o.vars⟩ h
      | act f a rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨ha, hf'⟩, hr⟩ := h
        simp only [Meaning.run]
        cases hc : called fs.functions f with
        | none => rfl
        | some f =>
          simp only [hc] at hf'
          obtain ⟨hpar, hbody⟩ := called_safe fs hf _ f hc
          simp only [ih.args types hg f.parameters a s o ha hf']
          cases evalArgs c fs n a s o with
          | over why => rfl
          | value vs o1 =>
            simp only [Got.ints, Got.end]
            rw [entered_moves, started_moves fs types (f.types fs) hg (agree_function fs f) f.parameters vs o1 hpar,
              ih.run (f.types fs) (agree_function fs f) f.answer f.body _ _ hbody]
            cases Meaning.run c fs n f.body (entered (s.kept fs) f.parameters vs) { o1 with vars := sharing fs o1.vars (filled f.parameters vs) } with
            | answered v o2 =>
              simp only [End.ints]
              rw [ints_back fs types (f.types fs) hg (agree_function fs f)]
              exact ih.run types hg answer rest s _ hr
            | ended s' o2 =>
              simp only [End.ints]
              rw [ints_back fs types (f.types fs) hg (agree_function fs f)]
              exact ih.run types hg answer rest s _ hr
            | _ => rfl
      | branch t yes no rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨ht, hy⟩, hn⟩, hr⟩ := h
        simp only [Meaning.run]
        rw [tested_moves types t s o (ih.eval types hg t s o ht)]
        cases (if t = .none then Got.value (Machine.flag c true) o else Meaning.eval c fs n t s o) with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.end, holds_moves]
          have hb : (if c.holds t.type x = true then yes else no).safe fs.functions types answer = true := by
            cases c.holds t.type x <;> simp [hy, hn]
          rw [ih.run types hg answer _ s o1 hb]
          cases Meaning.run c fs n (if c.holds t.type x = true then yes else no) s o1 with
          | ended s' o2 => exact ih.run types hg answer rest s' o2 hr
          | _ => rfl
      | loop t body rest =>
        have hall := h
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨ht, hb⟩, hr⟩ := h
        simp only [Meaning.run, ih.eval types hg t s o ht]
        cases Meaning.eval c fs n t s o with
        | over why => rfl
        | value x o1 =>
          simp only [Got.ints, Got.end, holds_moves]
          cases c.holds t.type x
          · simp only [Bool.false_eq_true, ite_false]
            exact ih.run types hg answer rest s o1 hr
          · simp only [ite_true]
            rw [ih.run types hg answer body s o1 hb]
            cases Meaning.run c fs n body s o1 with
            | ended s' o2 => exact ih.run types hg answer _ s' o2 hall
            | turned s' o2 => exact ih.run types hg answer _ s' o2 hall
            | stopped s' o2 => exact ih.run types hg answer rest s' o2 hr
            | _ => rfl
      | for_ first t step body rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hf1, ht⟩, hs⟩, hb⟩, hr⟩ := h
        have hall : (Program.for_ .done t step body rest).safe fs.functions types answer = true := by
          simp only [Program.safe, Bool.and_eq_true]
          exact ⟨⟨⟨⟨trivial, ht⟩, hs⟩, hb⟩, hr⟩
        simp only [Meaning.run]
        rw [ih.run types hg answer first s o hf1]
        cases Meaning.run c fs n first s o with
        | ended s1 o1 =>
          simp only [End.ints]
          rw [tested_moves types t s1 o1 (ih.eval types hg t s1 o1 ht)]
          cases (if t = .none then Got.value (Machine.flag c true) o1 else Meaning.eval c fs n t s1 o1) with
          | over why => rfl
          | value x o2 =>
            simp only [Got.ints, Got.end, holds_moves]
            cases c.holds t.type x
            · simp only [Bool.false_eq_true, ite_false]
              exact ih.run types hg answer rest s1 o2 hr
            · simp only [ite_true]
              rw [ih.run types hg answer body s1 o2 hb]
              cases Meaning.run c fs n body s1 o2 with
              | ended s2 o3 =>
                simp only [End.ints]
                rw [ih.run types hg answer step s2 o3 hs]
                cases Meaning.run c fs n step s2 o3 with
                | ended s3 o4 => exact ih.run types hg answer _ s3 o4 hall
                | _ => rfl
              | turned s2 o3 =>
                simp only [End.ints]
                rw [ih.run types hg answer step s2 o3 hs]
                cases Meaning.run c fs n step s2 o3 with
                | ended s3 o4 => exact ih.run types hg answer _ s3 o4 hall
                | _ => rfl
              | stopped s2 o3 => exact ih.run types hg answer rest s2 o3 hr
              | _ => rfl
        | _ => rfl
      | ret e rest =>
        simp only [Program.safe, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨he, ha⟩, _⟩ := h
        simp only [Meaning.run, ih.eval types hg e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 => simp [Got.ints, Got.end, End.ints, ha]
      | leave rest => rfl
      | stop rest => rfl
      | next rest => rfl
      | array t x sizes first rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hn, ht⟩, hf1⟩, hf2⟩, hr⟩ := h
        simp only [Meaning.run, ih.each types hg .int sizes s o hn ht]
        cases evalArgs c fs n sizes s o with
        | over why => rfl
        | value ns o1 =>
          simp only [Got.ints, Got.end, ih.each types hg t first s o1 hf1 hf2]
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
                have hh : (⟨(o2.ints types).heap ++ [⟨t, sizes, made.map (Option.map (rep t))⟩], (o2.ints types).outputs, (o2.ints types).vars⟩ : World Int) =
                    World.ints types ⟨o2.heap ++ [⟨t, sizes, made⟩], o2.outputs, o2.vars⟩ := by simp [World.ints, Row.ints]
                have hl : (o2.ints types).heap.length = o2.heap.length := by simp [World.ints]
                rw [hh, hl]
                exact ih.run types hg answer rest _ _ hr
      | store t x i e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hi, hw⟩, he⟩, ht⟩, hr⟩ := h
        have ht := beq_iff_eq.mp ht
        simp only [Meaning.run, ih.eval types hg e s o he]
        cases Meaning.eval c fs n e s o with
        | over why => rfl
        | value v o1 =>
          simp only [Got.ints, Got.end, ih.each types hg .word i s o1 hi hw]
          cases evalArgs c fs n i s o1 with
          | over why => rfl
          | value k o2 =>
            simp only [ht, values_moves, places_moves, save_moves]
            cases o2.save s t x ((valuesOf k).map c.place) v with
            | none => rfl
            | some o3 => exact ih.run types hg answer rest s o3 hr
      | clear t x b rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, num_moves t _ h.1, fill_moves]
        cases o.fill s t x (c.num t (spread t b)) with
        | none => rfl
        | some o1 => exact ih.run types hg answer rest s o1 h.2
      | quit e rest =>
        simp only [Program.safe, Bool.and_eq_true] at h
        simp only [Meaning.run, ih.eval types hg e s o h.1]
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
  result (run M source fuel source.whole ⟨fun _ => none⟩ ⟨[], [], fun _ => none⟩)

theorem same_outputs (source : Source) (h : source.safe = true) (fuel : Nat) :
    results python fuel source = results c fuel source := by
  simp only [Source.safe, Bool.and_eq_true, List.all_eq_true] at h
  have hw : (⟨[], [], fun _ => none⟩ : World Int) = World.ints source.types ⟨[], [], fun _ => none⟩ := rfl
  unfold results
  rw [hw, (moves source h.1 fuel).run source.types (agree_first source _) none source.whole _ _ h.2]
  cases run c source fuel source.whole ⟨fun _ => none⟩ ⟨[], [], fun _ => none⟩ <;> rfl

end Lng.Meaning
