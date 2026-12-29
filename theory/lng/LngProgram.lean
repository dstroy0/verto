/-!
# The program between two languages

A source goes to this program, and the program goes to a target. It holds no text of any language. Each operator is a
bridge word of the transpiler, and each value is a word of 32 places. A type tells how an operator reads its words:
with no sign, or signed.

`Source.safe` holds the programs that have the same outputs in each language of the atlas. Each expression has the
type that its place asks for. A constant is a word of its type. The count of a shift is below 32 for every input,
since C gives no value to another count.
-/

namespace LngProgram

/-- How an operator reads a word: with no sign, or signed. -/
inductive Ty
  | word | int
  deriving DecidableEq, Inhabited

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
  | .word => "word" | .int => "signed_word"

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
forms after it give 1 or 0. -/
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
  | arg (first rest : Expr)
  | none
  deriving DecidableEq, Inhabited

/-- The type of an expression. -/
def Expr.type : Expr → Ty
  | .var t _ | .num t _ | .bin _ t _ _ | .un _ t _ | .cast t _ | .pick t _ _ _ | .call t _ _ => t
  | .cmp .. | .unless _ | .both .. | .either .. => .int
  | .arg .. | .none => .word

/-- A program: its first statement, and then the program after it. `act` is a call whose answer nothing reads. `ret`
ends a function with an answer, and `leave` ends one that has none. `stop` ends a loop, and `next` ends one turn. -/
inductive Program
  | done
  | set (type : Ty) (name : String) (value : Expr) (rest : Program)
  | update (op : Bin) (name : String) (value : Expr) (rest : Program)
  | out (value : Expr) (rest : Program)
  | text (value : String) (rest : Program)
  | act (name : String) (args : Expr) (rest : Program)
  | branch (test : Expr) (yes no rest : Program)
  | loop (test : Expr) (body rest : Program)
  | ret (value : Expr) (rest : Program)
  | leave (rest : Program)
  | stop (rest : Program)
  | next (rest : Program)
  deriving DecidableEq, Inhabited

/-- A function: its name, its parameters, the type of its answer and its body. -/
structure Function where
  name : String
  parameters : List (String × Ty)
  answer : Option Ty
  body : Program
  deriving DecidableEq, Inhabited

/-- A whole source: its functions and its main program. -/
structure Source where
  functions : List Function
  main : Program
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
  | .ret e rest, second => .ret e (rest.append second)
  | .leave rest, second => .leave (rest.append second)
  | .stop rest, second => .stop (rest.append second)
  | .next rest, second => .next (rest.append second)

/-! ## The programs that move -/

/-- 1 where the value of the count is below 32 for every input. -/
def below : Expr → Bool
  | .num _ n => 0 ≤ n && n < 32
  | .bin .bitand _ left (.num _ n) => (0 ≤ n && n < 32) || below left
  | .bin .rem .word _ (.num _ n) => 0 < n && n ≤ 32
  | _ => false

/-- The types of the variables of one function. A name with no entry is a word. -/
abbrev Types := String → Ty

def typesOf (known : List (String × Ty)) : Types := fun x => (known.lookup x).getD .word

def inRange : Ty → Int → Bool
  | .word, n => 0 ≤ n && n < 4294967296
  | .int, n => -2147483648 ≤ n && n < 2147483648

/-- 1 where the arguments have the types of the parameters. -/
def fits : List (String × Ty) → Expr → Bool
  | [], .none => true
  | (_, t) :: more, .arg first rest => first.type == t && fits more rest
  | _, _ => false

def called (functions : List Function) (name : String) : Option Function := functions.find? (·.name == name)

def Expr.safe (functions : List Function) (types : Types) : Expr → Bool
  | .var t x => types x == t
  | .num t n => inRange t n
  | .bin op t left right =>
    left.safe functions types && right.safe functions types && left.type == t &&
      (if op.shifts then below right else right.type == t)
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
  | .arg first rest => first.safe functions types && rest.safe functions types
  | .none => true

/-- `answer` is the type of the answer of the function that holds the program. -/
def Program.safe (functions : List Function) (types : Types) (answer : Option Ty) : Program → Bool
  | .done => true
  | .set t x e rest =>
    types x == t && e.type == t && e.safe functions types && rest.safe functions types answer
  | .update op x e rest =>
    types x == .word && e.safe functions types && (if op.shifts then below e else e.type == .word) &&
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
  | .ret e rest => e.safe functions types && answer == some e.type && rest.safe functions types answer
  | .leave rest | .stop rest | .next rest => rest.safe functions types answer

/-- Each variable that a program sets, with its type. -/
def Program.sets : Program → List (String × Ty)
  | .done => []
  | .set t x _ rest => (x, t) :: rest.sets
  | .branch _ yes no rest => yes.sets ++ no.sets ++ rest.sets
  | .loop _ body rest => body.sets ++ rest.sets
  | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest | .ret _ rest | .leave rest | .stop rest
  | .next rest => rest.sets

def Function.types (f : Function) : Types := typesOf (f.parameters ++ f.body.sets)

def Function.safe (functions : List Function) (f : Function) : Bool :=
  f.parameters.all (fun p => f.types p.1 == p.2) && f.body.safe functions f.types f.answer

def Source.safe (source : Source) : Bool :=
  source.functions.all (·.safe source.functions) &&
    source.main.safe source.functions (typesOf source.main.sets) none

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
  | .arg first rest => first.words ++ rest.words
  | .none => []

def Program.words : Program → List (Ty × String)
  | .done => []
  | .set t _ e rest => (.word, "set") :: (.word, t.word_) :: (e.words ++ rest.words)
  | .update op _ e rest => (.word, op.assign) :: (e.words ++ rest.words)
  | .out e rest => (.word, "out") :: (e.words ++ rest.words)
  | .text _ rest => (.word, "out") :: rest.words
  | .act _ args rest => (.word, "unit") :: (args.words ++ rest.words)
  | .branch c yes no rest => (.word, "predicate") :: (c.words ++ yes.words ++ no.words ++ rest.words)
  | .loop c body rest => (.word, "loop") :: (c.words ++ body.words ++ rest.words)
  | .ret e rest => (.word, "unit") :: (e.words ++ rest.words)
  | .leave rest => (.word, "unit") :: rest.words
  | .stop rest | .next rest => (.word, "loop") :: rest.words

def Function.words (f : Function) : List (Ty × String) :=
  (.word, "unit") :: (f.parameters.map (fun p => (.word, p.2.word_)) ++ f.body.words)

def Source.words (source : Source) : List (Ty × String) :=
  (.word, "program") :: (source.functions.flatMap (·.words) ++ source.main.words)

end LngProgram
