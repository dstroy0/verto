/-!
# The program between two languages

A source goes to this program, and the program goes to a target. It holds no text of any language. Each operator is a
bridge word of the transpiler, and each value is a word of 32 places or of 64. A type tells how many places an operator
reads, and whether it reads them with no sign or signed.

`Source.safe` holds the programs that have the same outputs in each language of the atlas. Each expression has the
type that its place asks for. A constant is a word of its type. A step that has no value in C has none here, and no
program gives it one.
-/

namespace LngProgram

/-- How an operator reads a word: on 32 places with no sign or signed, or on 64 places with no sign or signed. -/
inductive Ty
  | word | int | wide | long
  deriving DecidableEq, Inhabited

def Ty.places : Ty → Nat
  | .word | .int => 32
  | .wide | .long => 64

def Ty.signed : Ty → Bool
  | .word | .wide => false
  | .int | .long => true

def Ty.all : List Ty := [.word, .int, .wide, .long]

/-- The operators on two words. -/
inductive Bin
  | add | sub | mul | div | rem | bitand | bitor | bitxor | shl | shr
  deriving DecidableEq, Inhabited

/-- The operators on one word. -/
inductive Un
  | neg | not
  deriving DecidableEq, Inhabited

/-- The comparisons of two words. -/
inductive Cmp
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Inhabited

/-- The bridge word of a type and of each operator. -/
def Ty.word_ : Ty → String
  | .word => "word" | .int => "signed_word" | .wide => "wide" | .long => "signed_wide"

def Bin.word : Bin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem" | .bitand => "bitand"
  | .bitor => "bitor" | .bitxor => "bitxor" | .shl => "shl" | .shr => "shr"

def Un.word : Un → String
  | .neg => "neg" | .not => "not"

def Cmp.word : Cmp → String
  | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .eq => "eq" | .ne => "ne"

/-- The bridge word of the assignment that holds an operator. -/
def Bin.assign (op : Bin) : String := op.word ++ "_assign"

def Bin.all : List Bin := [.add, .sub, .mul, .div, .rem, .bitand, .bitor, .bitxor, .shl, .shr]
def Un.all : List Un := [.neg, .not]
def Cmp.all : List Cmp := [.lt, .le, .gt, .ge, .eq, .ne]

def Bin.shifts (op : Bin) : Bool := op == .shl || op == .shr

/-- An expression. `call` takes its arguments as one `arg` after another up to `none`. A comparison and the three
forms after it give 1 or 0. `at_` is an element of an array. It takes an index for each size of the array, as one `arg`
after another, and no index has a sign. `ref` is an array as an argument, and `length` is
the first size of an array.

Two expressions change a variable. `assign` gives it a value, and that is the value of the expression too. `post` adds 1
to it or takes 1 from it, and gives the value before that. -/
inductive Expr
  | var (type : Ty) (name : String)
  | num (type : Ty) (value : Int)
  | bin (op : Bin) (type : Ty) (left right : Expr)
  | un (op : Un) (type : Ty) (left : Expr)
  | cast (type : Ty) (left : Expr)
  | cmp (op : Cmp) (type : Ty) (left right : Expr)
  | unless (left : Expr)
  | both (left right : Expr)
  | either (left right : Expr)
  | pick (type : Ty) (test yes no : Expr)
  | call (type : Ty) (name : String) (args : Expr)
  | at_ (type : Ty) (name : String) (indexes : Expr)
  | ref (type : Ty) (name : String)
  | length (name : String)
  | assign (type : Ty) (name : String) (value : Expr)
  | post (op : Bin) (type : Ty) (name : String)
  | arg (first rest : Expr)
  | none
  deriving DecidableEq, Inhabited

/-- The type of an expression. -/
def Expr.type : Expr → Ty
  | .var t _ | .num t _ | .bin _ t _ _ | .un _ t _ | .cast t _ | .pick t _ _ _ | .call t _ _ | .at_ t _ _ | .ref t _ | .assign t _ _ | .post _ t _ => t
  | .cmp .. | .unless _ | .both .. | .either .. => .int
  | .arg .. | .none | .length _ => .word

/-- A comment: what stands between its signs, and 1 where it has a sign at each end. -/
structure Remark where
  block : Bool
  text : String
  deriving DecidableEq, Inhabited

/-- The bridge word of a comment. -/
def Remark.word_ (remark : Remark) : String := if remark.block then "program_note" else "step_note"

/-- A program: its first statement, and then the program after it. `act` is a call whose answer nothing reads. `ret`
ends a function with an answer, and `leave` ends one that has none. `stop` ends a loop, and `next` ends one turn.

`declare` gives a variable no value. `for_` runs `first` once. Each turn then runs `body` and `step`, while `test` holds. A `next` in the body goes to the step,
and a `stop` leaves the loop with no step. A `bind` in `first` belongs to the loop.

A loop with no test has `none` there, and so has a `branch` that is a block alone.

`array` makes a new array of a type, with a size for each of its rows in each other.
With no first elements, no element has a value. With one or more, the others are 0. `store` gives an element a
value, and `clear` gives each byte of an array one value. `quit` ends the whole run with a status, and `abort` ends it
as a failure.

Three parts carry what the author wrote and change no output. `note` is a comment, and `beside` is 1 where it stands at
the end of the line before it. `marks` holds the bridge words of the declaration after it, such as `declare_constant`. `bind`
gives a variable of its own block or loop its first value. -/
inductive Program
  | done
  | set (type : Ty) (name : String) (value : Expr) (rest : Program)
  | update (op : Bin) (name : String) (value : Expr) (rest : Program)
  | out (value : Expr) (rest : Program)
  | text (value : String) (rest : Program)
  | act (name : String) (args : Expr) (rest : Program)
  | branch (test : Expr) (yes no rest : Program)
  | loop (test : Expr) (body rest : Program)
  | for_ (first : Program) (test : Expr) (step body rest : Program)
  | ret (value : Expr) (rest : Program)
  | leave (rest : Program)
  | stop (rest : Program)
  | next (rest : Program)
  | declare (type : Ty) (name : String) (rest : Program)
  | bind (type : Ty) (name : String) (value : Expr) (rest : Program)
  | marks (list : List String) (rest : Program)
  | note (beside : Bool) (remark : Remark) (rest : Program)
  | array (type : Ty) (name : String) (sizes first : Expr) (rest : Program)
  | store (type : Ty) (name : String) (indexes value : Expr) (rest : Program)
  | clear (type : Ty) (name : String) (byte : Nat) (rest : Program)
  | quit (status : Expr) (rest : Program)
  | abort (rest : Program)
  deriving DecidableEq, Inhabited

/-- How the author writes an array that a function takes: as a pointer, with no first size, or with one. C reads the three
in the same way (C11 6.7.6.3 paragraph 7), and each says another thing to a person. -/
inductive Shape
  | pointer
  | bare
  | sized (first : Nat)
  deriving DecidableEq, Inhabited

/-- A parameter: its name and its type. An array goes to a function as itself, and not as a copy. `rows` holds its sizes
after the first one. `marks` holds the bridge words of its declaration. -/
structure Parameter where
  name : String
  type : Ty
  array : Bool
  rows : List Nat := []
  marks : List String := []
  shape : Shape := .pointer
  deriving DecidableEq, Inhabited

/-- A function: its name, its parameters, the type of its answer and its body. It also has the comments before it, and
the bridge words of its declaration. -/
structure Function where
  name : String
  parameters : List Parameter
  answer : Option Ty
  body : Program
  notes : List Remark := []
  marks : List String := []
  deriving DecidableEq, Inhabited

/-- A whole source: its functions and its main program, with the comments at its top. `statics` makes the variables outside
the functions, each with its first value. Each function has them, and a change of one lasts. -/
structure Source where
  functions : List Function
  main : Program
  notes : List Remark := []
  statics : Program := .done
  deriving DecidableEq, Inhabited

/-- `first`, and then `second`. -/
def Program.append : Program → Program → Program
  | .done, second => second
  | .set t x e rest, second => .set t x e (rest.append second)
  | .update op x e rest, second => .update op x e (rest.append second)
  | .out e rest, second => .out e (rest.append second)
  | .text t rest, second => .text t (rest.append second)
  | .act f args rest, second => .act f args (rest.append second)
  | .branch c yes no rest, second => .branch c yes no (rest.append second)
  | .loop c body rest, second => .loop c body (rest.append second)
  | .for_ first c step body rest, second => .for_ first c step body (rest.append second)
  | .ret e rest, second => .ret e (rest.append second)
  | .leave rest, second => .leave (rest.append second)
  | .stop rest, second => .stop (rest.append second)
  | .next rest, second => .next (rest.append second)
  | .bind t x e rest, second => .bind t x e (rest.append second)
  | .marks ws rest, second => .marks ws (rest.append second)
  | .note b t rest, second => .note b t (rest.append second)
  | .declare t x rest, second => .declare t x (rest.append second)
  | .array t x n first rest, second => .array t x n first (rest.append second)
  | .store t x i e rest, second => .store t x i e (rest.append second)
  | .clear t x b rest, second => .clear t x b (rest.append second)
  | .quit e rest, second => .quit e (rest.append second)
  | .abort rest, second => .abort (rest.append second)

/-! ## The programs that move -/

/-- 1 where the value of the count is below `limit` for every input. The text of Python then needs no check of it. -/
def below (limit : Int) : Expr → Bool
  | .num _ n => 0 ≤ n && n < limit
  | .bin .bitand t left (.num _ n) => (0 ≤ n && n < limit) || (left.type == t && below limit left)
  | .bin .rem t _ (.num _ n) => !t.signed && 0 < n && n ≤ limit
  | _ => false

/-- The types of the variables of one function. A name with no entry is a word. -/
abbrev Types := String → Ty

def typesOf (known : List (String × Ty)) : Types := fun x => (known.lookup x).getD .word

def inRange : Ty → Int → Bool
  | .word, n => 0 ≤ n && n < 4294967296
  | .int, n => -2147483648 ≤ n && n < 2147483648
  | .wide, n => 0 ≤ n && n < 18446744073709551616
  | .long, n => -9223372036854775808 ≤ n && n < 9223372036854775808

/-- 1 where the arguments have the types of the parameters. -/
def fits : List Parameter → Expr → Bool
  | [], .none => true
  | p :: more, .arg first rest => first.type == p.type && fits more rest
  | _, _ => false

/-- 1 where each value of a chain has the type `t`. -/
def Expr.each (t : Ty) : Expr → Bool
  | .none => true
  | .arg first rest => first.type == t && rest.each t
  | _ => false

/-- The word whose bytes are each `byte`, as a value of its type. -/
def spread (t : Ty) (byte : Nat) : Int :=
  let n : Int := (byte * 16843009 : Nat)
  let wide : Int := (byte * 72340172838076673 : Nat)
  match t with
  | .word => n
  | .int => if n < 2147483648 then n else n - 4294967296
  | .wide => wide
  | .long => if wide < 9223372036854775808 then wide else wide - 18446744073709551616

def called (functions : List Function) (name : String) : Option Function := functions.find? (·.name == name)

def Expr.safe (functions : List Function) (types : Types) : Expr → Bool
  | .var t x => types x == t
  | .num t n => inRange t n
  | .bin op t left right =>
    left.safe functions types && right.safe functions types && left.type == t && (op.shifts || right.type == t)
  | .un _ t left => left.safe functions types && left.type == t
  | .cast _ left => left.safe functions types
  | .cmp _ t left right =>
    left.safe functions types && right.safe functions types && left.type == t && right.type == t
  | .unless left => left.safe functions types
  | .both left right | .either left right => left.safe functions types && right.safe functions types
  | .pick t test yes no =>
    test.safe functions types && yes.safe functions types && no.safe functions types && yes.type == t && no.type == t
  | .call t name args =>
    args.safe functions types && (match called functions name with
      | some f => fits f.parameters args && f.answer == some t
      | Option.none => false)
  | .at_ _ _ i => i.safe functions types && i.each .word
  | .ref .. | .length _ => true
  | .assign t x e => types x == t && e.type == t && e.safe functions types
  | .post op t x => types x == t && !op.shifts
  | .arg first rest => first.safe functions types && rest.safe functions types
  | .none => true

/-- `answer` is the type of the answer of the function that holds the program. -/
def Program.safe (functions : List Function) (types : Types) (answer : Option Ty) : Program → Bool
  | .done => true
  | .set t x e rest | .bind t x e rest =>
    types x == t && e.type == t && e.safe functions types && rest.safe functions types answer
  | .update op x e rest =>
    types x == .word && e.safe functions types && (op.shifts || e.type == .word) &&
      rest.safe functions types answer
  | .out e rest => e.safe functions types && rest.safe functions types answer
  | .text _ rest => rest.safe functions types answer
  | .act name args rest =>
    args.safe functions types && (match called functions name with
      | some f => fits f.parameters args
      | none => false) && rest.safe functions types answer
  | .branch c yes no rest =>
    c.safe functions types && yes.safe functions types answer && no.safe functions types answer &&
      rest.safe functions types answer
  | .loop c body rest => c.safe functions types && body.safe functions types answer && rest.safe functions types answer
  | .for_ first c step body rest =>
    first.safe functions types answer && c.safe functions types && step.safe functions types answer &&
      body.safe functions types answer && rest.safe functions types answer
  | .ret e rest => e.safe functions types && answer == some e.type && rest.safe functions types answer
  | .leave rest | .stop rest | .next rest | .abort rest | .marks _ rest | .note _ _ rest => rest.safe functions types answer
  | .declare t x rest => types x == t && rest.safe functions types answer
  | .array t _ n first rest =>
    n.safe functions types && n.each .int && first.safe functions types && first.each t &&
      rest.safe functions types answer
  | .store t _ i e rest =>
    i.safe functions types && i.each .word && e.safe functions types && e.type == t && rest.safe functions types answer
  | .clear t _ b rest => inRange t (spread t b) && rest.safe functions types answer
  | .quit e rest => e.safe functions types && rest.safe functions types answer

/-- Each variable that a program sets, with its type. -/
def Program.sets : Program → List (String × Ty)
  | .done => []
  | .set t x _ rest | .declare t x rest | .bind t x _ rest => (x, t) :: rest.sets
  | .branch _ yes no rest => yes.sets ++ no.sets ++ rest.sets
  | .loop _ body rest => body.sets ++ rest.sets
  | .for_ first _ step body rest => first.sets ++ step.sets ++ body.sets ++ rest.sets
  | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest | .ret _ rest | .leave rest | .stop rest
  | .next rest | .abort rest | .marks _ rest | .note _ _ rest | .array _ _ _ _ rest | .store _ _ _ _ rest | .clear _ _ _ rest | .quit _ rest => rest.sets

/-- The parameters that hold a value, each with its type. -/
def Function.values (f : Function) : List (String × Ty) := (f.parameters.filter (!·.array)).map fun p => (p.name, p.type)

/-- Each array that a program makes. -/
def Program.makes : Program → List String
  | .array _ x _ _ rest => x :: rest.makes
  | .done => []
  | .branch _ yes no rest => yes.makes ++ no.makes ++ rest.makes
  | .loop _ body rest => body.makes ++ rest.makes
  | .for_ first _ step body rest => first.makes ++ step.makes ++ body.makes ++ rest.makes
  | .set _ _ _ rest | .bind _ _ _ rest | .declare _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest
  | .ret _ rest | .leave rest | .stop rest | .next rest | .store _ _ _ _ rest | .clear _ _ _ rest | .quit _ rest | .abort rest
  | .marks _ rest | .note _ _ rest => rest.makes

/-- The variables outside the functions, each with its type. -/
def Source.shared (source : Source) : List (String × Ty) := source.statics.sets

def Source.shares (source : Source) (x : String) : Bool := source.shared.any (·.1 == x)

def Function.types (source : Source) (f : Function) : Types := typesOf (source.shared ++ f.values ++ f.body.sets)

def Function.safe (source : Source) (f : Function) : Bool :=
  f.parameters.all (fun p => p.array || f.types source p.name == p.type) && f.body.safe source.functions (f.types source) f.answer

/-- The program that a run starts with: the variables outside the functions, and then the main program. -/
def Source.whole (source : Source) : Program := source.statics.append source.main

def Source.types (source : Source) : Types := typesOf (source.shared ++ source.main.sets)

def Source.safe (source : Source) : Bool :=
  source.functions.all (·.safe source) && source.whole.safe source.functions source.types none

/-! ## The bridge words that a source uses, each with how it reads its words -/

def Expr.words : Expr → List (Ty × String)
  | .var t _ | .num t _ => [(.word, t.word_)]
  | .bin op t left right => (t, op.word) :: (left.words ++ right.words)
  | .un op t left => (t, op.word) :: left.words
  | .cast t left => (.word, t.word_) :: left.words
  | .cmp op t left right => (t, op.word) :: (left.words ++ right.words)
  | .unless left => (left.type, "unless") :: left.words
  | .both left right | .either left right => (.word, "predicate") :: (left.words ++ right.words)
  | .pick _ test yes no => (.word, "predicate") :: (test.words ++ yes.words ++ no.words)
  | .call _ _ args => (.word, "unit") :: args.words
  | .at_ t _ i => (.word, t.word_) :: (.word, "words") :: i.words
  | .ref t _ => [(.word, t.word_), (.word, "words")]
  | .length _ => [(.word, "words_size")]
  | .assign t _ e => (.word, "value_set_read") :: (.word, t.word_) :: e.words
  | .post op t _ => [(.word, "value_read_set"), (.word, t.word_), (t, op.word)]
  | .arg first rest => first.words ++ rest.words
  | .none => []

def Program.words : Program → List (Ty × String)
  | .done => []
  | .marks ws rest => ws.map (.word, ·) ++ rest.words
  | .note _ remark rest => (.word, remark.word_) :: rest.words
  | .set t _ e rest | .bind t _ e rest => (.word, "set") :: (.word, t.word_) :: (e.words ++ rest.words)
  | .update op _ e rest => (.word, op.assign) :: (e.words ++ rest.words)
  | .out e rest => (.word, "out") :: (e.words ++ rest.words)
  | .text _ rest => (.word, "out") :: rest.words
  | .act _ args rest => (.word, "unit") :: (args.words ++ rest.words)
  | .branch c yes no rest => (.word, "predicate") :: (c.words ++ yes.words ++ no.words ++ rest.words)
  | .loop c body rest => (.word, "loop") :: (c.words ++ body.words ++ rest.words)
  | .for_ first c step body rest => (.word, "loop_next") :: (first.words ++ c.words ++ step.words ++ body.words ++ rest.words)
  | .ret e rest => (.word, "unit") :: (e.words ++ rest.words)
  | .leave rest => (.word, "unit") :: rest.words
  | .stop rest | .next rest => (.word, "loop") :: rest.words
  | .declare t _ rest => (.word, t.word_) :: rest.words
  | .array t _ n first rest => (.word, t.word_) :: (.word, "words") :: (n.words ++ first.words ++ rest.words)
  | .store t _ i e rest => (.word, t.word_) :: (.word, "words") :: (i.words ++ e.words ++ rest.words)
  | .clear t _ _ rest => (.word, t.word_) :: (.word, "words") :: rest.words
  | .quit e rest => (.word, "stopped") :: (e.words ++ rest.words)
  | .abort rest => (.word, "stopped") :: rest.words

def Function.words (f : Function) : List (Ty × String) :=
  (.word, "unit") :: (f.parameters.flatMap (fun p => (.word, p.type.word_) :: p.marks.map (.word, ·)) ++ f.marks.map (.word, ·) ++
    f.notes.map (fun n => (.word, n.word_)) ++ f.body.words)

def Source.words (source : Source) : List (Ty × String) :=
  (.word, "program") :: (if source.statics = .done then [] else [(.word, "declare_file")]) ++ source.statics.words ++ (source.notes.map (fun n => (.word, n.word_)) ++ source.functions.flatMap (·.words) ++ source.main.words)

end LngProgram
