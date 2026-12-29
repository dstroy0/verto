/-!
# The program between two languages

A source goes to this program, and the program goes to a target. It holds no text of any language. Each operator is a
bridge word of the transpiler, and each value is a word of 32 places.

`safe` holds the programs that have the same outputs in each language of the atlas. A constant is a word. The count of
a shift is below 32 for every input, since C gives no value to another count.
-/

namespace LngProgram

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

/-- The bridge word of an operator. -/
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

/-- An expression, whose value is a word. -/
inductive Expr
  | var (name : String)
  | num (value : Nat)
  | bin (op : Bin) (left right : Expr)
  | un (op : Un) (left : Expr)
  deriving DecidableEq, Inhabited

/-- A condition. Its value is true or false, and no expression holds it. -/
inductive Cond
  | cmp (op : Cmp) (left right : Expr)
  | unless (left : Expr)
  deriving DecidableEq, Inhabited

/-- A program: its first statement, and then the program after it. -/
inductive Program
  | done
  | set (name : String) (value : Expr) (rest : Program)
  | flag (name : String) (value : Cond) (rest : Program)
  | update (op : Bin) (name : String) (value : Expr) (rest : Program)
  | out (value : Expr) (rest : Program)
  | text (value : String) (rest : Program)
  | branch (test : Cond) (yes no rest : Program)
  | loop (test : Cond) (body rest : Program)
  deriving DecidableEq, Inhabited

/-- `first`, and then `second`. -/
def Program.append : Program → Program → Program
  | .done, second => second
  | .set x e rest, second => .set x e (rest.append second)
  | .flag x c rest, second => .flag x c (rest.append second)
  | .update op x e rest, second => .update op x e (rest.append second)
  | .out e rest, second => .out e (rest.append second)
  | .text t rest, second => .text t (rest.append second)
  | .branch c yes no rest, second => .branch c yes no (rest.append second)
  | .loop c body rest, second => .loop c body (rest.append second)

/-- 1 where the value of the count is below 32 for every input. -/
def below : Expr → Bool
  | .num n => n < 32
  | .bin .bitand left (.num n) => n < 32 || below left
  | .bin .bitand (.num n) right => n < 32 || below right
  | .bin .rem _ (.num n) => 0 < n && n ≤ 32
  | _ => false

def Expr.safe : Expr → Bool
  | .var _ => true
  | .num n => n < 4294967296
  | .bin op left right => left.safe && right.safe && (!(op == .shl || op == .shr) || below right)
  | .un _ left => left.safe

def Cond.safe : Cond → Bool
  | .cmp _ left right => left.safe && right.safe
  | .unless left => left.safe

def Program.safe : Program → Bool
  | .done => true
  | .set _ e rest => e.safe && rest.safe
  | .flag _ c rest => c.safe && rest.safe
  | .update op _ e rest => e.safe && (!(op == .shl || op == .shr) || below e) && rest.safe
  | .out e rest => e.safe && rest.safe
  | .text _ rest => rest.safe
  | .branch c yes no rest => c.safe && yes.safe && no.safe && rest.safe
  | .loop c body rest => c.safe && body.safe && rest.safe

/-! ## The bridge words that a program uses -/

def Expr.words : Expr → List String
  | .var _ => ["word"]
  | .num _ => ["word"]
  | .bin op left right => op.word :: (left.words ++ right.words)
  | .un op left => op.word :: left.words

def Cond.words : Cond → List String
  | .cmp op left right => op.word :: (left.words ++ right.words)
  | .unless left => "unless" :: left.words

def Program.words : Program → List String
  | .done => []
  | .set _ e rest => "set" :: (e.words ++ rest.words)
  | .flag _ c rest => "set" :: (c.words ++ rest.words)
  | .update op _ e rest => op.assign :: (e.words ++ rest.words)
  | .out e rest => "out" :: (e.words ++ rest.words)
  | .text _ rest => "out" :: rest.words
  | .branch c yes no rest => "predicate" :: (c.words ++ yes.words ++ no.words ++ rest.words)
  | .loop c body rest => "loop" :: (c.words ++ body.words ++ rest.words)

end LngProgram
