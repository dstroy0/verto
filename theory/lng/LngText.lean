import LngLift
import LngProgram

/-!
# A source, from one language to another

A language has two tables. The canonical table is its chart, `<target>_lng.tsv`, and the probe of each row is the form
of its symbol. The dirty table is `<target>_dirty.tsv`. Each row gives a defect, the canonical symbol that it stands
for, and the form that takes its place.

`read` takes a source to a program (LngProgram.lean). A statement in neither table is a question. A source with a
question gives each one with its line, and no program. `write` gives the canonical source of a program.

`translate` reads a source and lifts each bridge word of its program with `LngLift.lift`. It then writes the target
and reads the target back. It gives the target only where that program is the program of the source.
`Lng/moves.lean` proves what follows from that.

* `read_write`: the reader gives back each text that the writer writes, for every text that a source can hold.
-/

namespace LngText

open LngProgram

/-! ## The text between two quotes -/

/-- A character that stands for itself between two quotes. -/
def plain (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

/-- The four characters that take a backslash. C and Python write each of them the same way. -/
def escaped (c : Char) : Bool := c == '\n' || c == '\t' || c == '"' || c == '\\'

/-- A character that a text can hold. -/
def held (c : Char) : Bool := plain c || escaped c

/-- The character between two quotes. -/
def escape (c : Char) : List Char :=
  if c = '\n' then ['\\', 'n'] else if c = '\t' then ['\\', 't'] else if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\'] else [c]

/-- The character that a backslash and `c` give, or none where the two languages do not agree on it. -/
def unescape (c : Char) : Option Char :=
  if c = 'n' then some '\n' else if c = 't' then some '\t' else if c = '"' then some '"'
  else if c = '\\' then some '\\' else none

/-- The text up to the quote that closes it, and what follows the quote. None where a character has no reading. -/
def readText : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c = '"' then some ([], rest)
    else if c = '\\' then
      match rest with
      | [] => none
      | d :: more =>
        match unescape d, readText more with
        | some e, some (text, after) => some (e :: text, after)
        | _, _ => none
    else if plain c then
      match readText rest with
      | some (text, after) => some (c :: text, after)
      | none => none
    else none

/-- The text as a source holds it, without its quotes. -/
def writeText (text : List Char) : List Char := text.flatMap escape

theorem read_write (rest : List Char) :
    ∀ text : List Char, (∀ c ∈ text, held c = true) → readText (writeText text ++ '"' :: rest) = some (text, rest)
  | [], _ => by rw [readText.eq_def]; simp [writeText]
  | c :: more, h => by
    have ih := read_write rest more (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hc := h c (List.mem_cons_self ..)
    have step : writeText (c :: more) ++ '"' :: rest = escape c ++ (writeText more ++ '"' :: rest) := by
      simp [writeText, List.flatMap_cons, List.append_assoc]
    rw [step]
    unfold escape
    split
    · rename_i e; subst e; rw [readText.eq_def]; simp [unescape, ih]
    · split
      · rename_i e; subst e; rw [readText.eq_def]; simp [unescape, ih]
      · split
        · rename_i e; subst e; rw [readText.eq_def]; simp [unescape, ih]
        · split
          · rename_i e; subst e; rw [readText.eq_def]; simp [unescape, ih]
          · rename_i h1 h2 h3 h4
            have hp : plain c = true := by simpa [held, escaped, h1, h2, h3, h4] using hc
            rw [readText.eq_def]; simp [h3, h4, hp, ih]

/-- The text with its quotes. -/
def quoted (text : String) : String := "\"" ++ String.ofList (writeText text.toList) ++ "\""

/-- 1 where the text holds two question marks in a row, which C can read as the start of a trigraph. -/
def questions : List Char → Bool
  | '?' :: '?' :: _ => true
  | _ :: rest => questions rest
  | [] => false

/-! ## The tokens of a source -/

/-- A token: a name, a number, a text, one mark, or a line that starts with `#`. -/
inductive Token
  | name (word : String)
  | num (shown : String)
  | text (value : String)
  | mark (word : String)
  | line (words : String)
  deriving Inhabited, DecidableEq

/-- A token and its line, counted from 1. -/
structure Placed where
  token : Token
  place : Nat
  deriving Inhabited

/-- How a language holds its statements. A `block` language takes its blocks from the margin of each line. -/
structure Layout where
  block : Bool
  head : String
  declare : String
  assign : String
  truth : String
  show_ : String
  number : String
  deriving Inhabited

/-- The layout of each language that this module reads and writes. The names in a form are its gaps. -/
def layoutOf : String → Option Layout
  | "c" => some ⟨false, "int main(void)", "uint32_t answer = right;", "answer = right;", "answer = right;",
      "printf(\"%u\\n\", right);", "u"⟩
  | "python" => some ⟨true, "", "answer = right", "answer = right", "answer = int(right)", "print(right)", ""⟩
  | _ => none

def inName (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The marks of more than one character, the longest first. -/
def marks : List (List Char) :=
  ["<<=", ">>=", "...", "//=", "**=", "&&", "||", "<<", ">>", "<=", ">=", "==", "!=", "+=", "-=", "*=", "/=", "%=",
   "&=", "|=", "^=", "->", "++", "--", "//", "**", ":="].map String.toList

/-- What follows the first `*/`, with the count of the lines before it. None where the comment does not close. -/
def closed (lines : Nat) : List Char → Option (Nat × List Char)
  | '*' :: '/' :: rest => some (lines, rest)
  | '\n' :: rest => closed (lines + 1) rest
  | _ :: rest => closed lines rest
  | [] => none

/-- The tokens of `source` from the line `place`. What no rule reads is a mark, which no form holds. -/
partial def tokensFrom (block : Bool) (place : Nat) (source : List Char) : List Placed :=
  match source with
  | [] => []
  | c :: rest =>
    let next := tokensFrom block
    if c == '\n' then next (place + 1) rest
    else if c == ' ' || c == '\t' || c == '\r' then next place rest
    else if !block && c == '/' && rest.head? == some '*' then
      match closed 0 rest.tail with
      | some (lines, after) => next (place + lines) after
      | none => ⟨.mark "/*", place⟩ :: []
    else if (!block && c == '/' && rest.head? == some '/') || (block && c == '#') then
      let (words, after) := source.span (· != '\n')
      -- a backslash at the end of a line comment takes the next line into it
      if words.getLast? == some '\\' then ⟨.mark "\\", place⟩ :: next place after else next place after
    else if c == '#' then
      let (words, after) := source.span (· != '\n')
      ⟨.line (String.ofList (words.filter (fun w => w != ' ' && w != '\t' && w != '\r'))), place⟩ :: next place after
    else if c == '"' then
      match readText rest with
      | some (text, after) => ⟨.text (String.ofList text), place⟩ :: next place after
      | none => ⟨.mark "\"", place⟩ :: next place rest
    else if inName c then
      let (word, after) := source.span inName
      ⟨if c.isDigit then .num (String.ofList word) else .name (String.ofList word), place⟩ :: next place after
    else
      match marks.find? (·.isPrefixOf source) with
      | some word => ⟨.mark (String.ofList word), place⟩ :: next place (source.drop word.length)
      | none => ⟨.mark (String.singleton c), place⟩ :: next place rest

def tokensOf (layout : Layout) (source : String) : List Placed := tokensFrom layout.block 1 source.toList

def bare (placed : List Placed) : List Token := placed.map (·.token)

/-! ## The tables -/

/-- A row of a canonical table: what the lift reads of it, its type, its probe and its expected output. -/
structure Row where
  side : LngLift.Side
  type : String
  probe : String
  expected : String
  deriving Inhabited

/-- A row of a dirty table: the defect, the canonical symbol that it stands for, and the form that takes its place. A
text of the defect holds no character of `refuses`. -/
structure Defect where
  defect : String
  symbol : String
  form : String
  refuses : String
  deriving Inhabited

structure Language where
  name : String
  rows : List Row
  dirty : List Defect
  layout : Layout
  deriving Inhabited

/-- The rows of a tsv, each a function from a column's name to its cell. -/
def tableOf (text : String) : List (String → String) :=
  match ((text.replace "\r" "").splitOn "\n").filter (· != "") with
  | [] => []
  | head :: rest =>
    let columns := head.splitOn "\t"
    rest.map fun line =>
      let cells := columns.zip (line.splitOn "\t")
      fun column => (cells.lookup column).getD ""

def rowsOf (text : String) : List Row :=
  (tableOf text).map fun cell =>
    ⟨⟨cell "transpiler", cell "word", cell "witness"⟩, cell "type", cell "probe", cell "expected"⟩

def dirtyOf (text : String) : List Defect :=
  (tableOf text).map fun cell => ⟨cell "defect", cell "symbol", cell "form", cell "refuses"⟩

def crossingsOf (text : String) : List LngLift.Crossing :=
  (tableOf text).map fun cell => ⟨cell "word", cell "type", cell "anchor", cell "target"⟩

/-- The row that bridges to `word`. -/
def rowOf (language : Language) (word : String) : Row :=
  (language.rows.find? (·.side.transpiler == word)).getD default

/-- The faults of a dirty table against its canonical table: the three laws of a defect legend. -/
def faults (language : Language) : List String :=
  let symbols := language.rows.map (·.side.word)
  let form := fun text => bare (tokensOf language.layout text)
  let canonical := [language.layout.head, language.layout.declare, language.layout.assign, language.layout.show_].map form
    ++ language.rows.map (fun r => form r.probe)
  let defects := language.dirty.map (fun d => form d.defect)
  language.dirty.filterMap fun d =>
    if canonical.contains (form d.defect) then some s!"{language.name}'s defect {d.defect} is canonical"
    else if !symbols.contains d.symbol then
      some s!"{language.name}'s defect {d.defect} stands for {d.symbol}, which is no symbol"
    else if defects.count (form d.defect) != 1 then some s!"{language.name}'s defect {d.defect} has two rows"
    else none

/-! ## Expressions as a source holds them -/

/-- An expression by its marks. A number has its value, 1 where C reads it as unsigned, and its text. -/
inductive Raw
  | name (word : String)
  | num (value : Nat) (unsigned : Bool) (shown : String)
  | bin (mark : String) (left right : Raw)
  | un (mark : String) (left : Raw)
  deriving Inhabited, DecidableEq

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none

def digits (base : Nat) (word : List Char) : Option Nat :=
  if word.isEmpty then none
  else word.foldl (fun sum c => match sum, hexDigit c with
    | some n, some d => if d < base then some (n * base + d) else none
    | _, _ => none) (some 0)

/-- The value of a number. A number that starts with 0 and has more digits is octal in C, and has no reading here. -/
def numberOf (layout : Layout) (shown : String) : Option Raw :=
  let word := shown.toList
  let suffixed := !layout.block && (word.getLast? == some 'u' || word.getLast? == some 'U')
  let body := if suffixed then word.dropLast else word
  let value := match body with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => digits 16 rest
    | ['0'] => some 0
    | '0' :: _ => none
    | _ => digits 10 body
  match value with
  | some n =>
    -- a number of C with no suffix is an int up to 2^31, and a wider type past it
    if n < (if suffixed || layout.block then 4294967296 else 2147483648) then some (.num n (suffixed || layout.block) shown)
    else none
  | none => none

/-- How tight each mark holds its two sides, the tightest highest. The two languages differ. -/
def tight (block : Bool) (mark : String) : Option Nat :=
  let level := fun (groups : List (List String)) =>
    (groups.zipIdx 1).findSome? fun (group, at_) => if group.contains mark then some at_ else none
  if block then
    level [["<", "<=", ">", ">=", "==", "!="], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*", "//", "%"]]
  else level [["|"], ["^"], ["&"], ["==", "!="], ["<", "<=", ">", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]

mutual

/-- An operand: a name, a number, an operand under a mark, or an expression in parentheses. -/
partial def operand (layout : Layout) (given_ : List Placed) : Option (Raw × List Placed) :=
  match given_ with
  | ⟨.name "not", _⟩ :: rest =>
    -- Python's not holds less than a comparison, and so it takes a whole comparison
    if layout.block then (expression layout 1 rest).map fun (raw, after) => (.un "not" raw, after)
    else some (.name "not", rest)
  | ⟨.name word, _⟩ :: rest => some (.name word, rest)
  | ⟨.num shown, _⟩ :: rest => (numberOf layout shown).map (·, rest)
  | ⟨.mark "(", _⟩ :: rest =>
    match expression layout 1 rest with
    | some (raw, ⟨.mark ")", _⟩ :: after) => some (raw, after)
    | _ => none
  | ⟨.mark mark, _⟩ :: rest =>
    if mark == "-" || mark == "~" || (mark == "!" && !layout.block) then
      (operand layout rest).map fun (raw, after) => (.un mark raw, after)
    else none
  | _ => none

/-- The expression whose marks hold at `floor` or tighter. -/
partial def expression (layout : Layout) (floor : Nat) (given_ : List Placed) : Option (Raw × List Placed) :=
  (operand layout given_).bind fun (left, rest) => tail layout floor left rest

/-- The marks and operands after `left`. Python joins two comparisons in a row, which C does not. -/
partial def tail (layout : Layout) (floor : Nat) (left : Raw) (given_ : List Placed) : Option (Raw × List Placed) :=
  match given_ with
  | ⟨.mark mark, _⟩ :: rest =>
    match tight layout.block mark with
    | none => some (left, given_)
    | some level =>
      if level < floor then some (left, given_)
      else
        (expression layout (level + 1) rest).bind fun (right, after) =>
          let chained := layout.block && level == 1 && (match after with
            | ⟨.mark more, _⟩ :: _ => tight true more == some 1
            | _ => false)
          if chained then none else tail layout floor (.bin mark left right) after
  | _ => some (left, given_)

end

/-- The expression as a source holds it. Each operand that is no name and no number has its parentheses. -/
def Raw.shown : Raw → String
  | .name word => word
  | .num _ _ shown => shown
  | .bin mark left right => side left ++ " " ++ mark ++ " " ++ side right
  | .un mark left => mark ++ (if mark == "not" then " " else "") ++ side left
where
  side : Raw → String
    | .name word => word
    | .num _ _ shown => shown
    | .bin mark left right => "(" ++ side left ++ " " ++ mark ++ " " ++ side right ++ ")"
    | .un mark left => "(" ++ mark ++ (if mark == "not" then " " else "") ++ side left ++ ")"

/-- `raw` read against the form `form`, whose names `left` and `right` are gaps. -/
def Raw.against : Raw → Raw → List (String × Raw) → Option (List (String × Raw))
  | .name word, raw, held =>
    match held.lookup word with
    | some before => if before == raw then some held else none
    | none => some ((word, raw) :: held)
  | .num n _ _, .num m _ _, held => if n == m then some held else none
  | .bin f l r, .bin g l' r', held => if f == g then (l.against l' held).bind (r.against r') else none
  | .un f l, .un g l', held => if f == g then l.against l' held else none
  | _, _, _ => none

/-- The form with an expression in each gap. -/
def Raw.fill (gaps : String → Raw) : Raw → Raw
  | .name word => gaps word
  | .num n u shown => .num n u shown
  | .bin mark left right => .bin mark (left.fill gaps) (right.fill gaps)
  | .un mark left => .un mark (left.fill gaps)

/-- The forms of a language, each read once from the probe of its row. -/
structure Forms where
  bins : List (Bin × Raw)
  uns : List (Un × Raw)
  cmps : List (Cmp × Raw)
  zero : Raw
  updates : List (Bin × String)
  word : String
  deriving Inhabited

/-- What the probe of the row for `word` gives `answer`. -/
def formOf (language : Language) (word : String) : Raw :=
  match tokensOf language.layout (rowOf language word).probe with
  | _ :: _ :: rest => ((expression language.layout 1 rest).map (·.1)).getD (.name "")
  | _ => .name ""

/-- The probe of a compound assignment up to the part that reads its answer. -/
def updateOf (language : Language) (word : String) : String :=
  let probe := (rowOf language word).probe
  match probe.splitOn "answer = left" with
  | [] => probe
  | first :: _ => String.ofList ((first.toList.reverse.dropWhile (fun c => c == ' ' || (c == ';' && language.layout.block))).reverse)

def formsOf (language : Language) : Forms where
  bins := Bin.all.map fun op => (op, formOf language op.word)
  uns := Un.all.map fun op => (op, formOf language op.word)
  cmps := Cmp.all.map fun op => (op, formOf language op.word)
  zero := formOf language "unless"
  updates := Bin.all.map fun op => (op, updateOf language op.assign)
  word := (rowOf language "word").side.word

/-! ## An expression to the program -/

/-- The expression of the program, and 1 where C reads its value as unsigned. An operator on two signed numbers has
no reading, since the bridge words are operators on unsigned words. -/
partial def exprOf (forms : Forms) (raw : Raw) : Option (Expr × Bool) :=
  match raw with
  | .name word => some (.var word, true)
  | .num n unsigned _ => some (.num n, unsigned)
  | _ =>
    let two := forms.bins.findSome? fun (op, form) => (form.against raw []).bind fun held =>
      match (held.lookup "left").bind (exprOf forms), (held.lookup "right").bind (exprOf forms) with
      | some (l, ul), some (r, ur) =>
        if ul || (ur && op != .shl && op != .shr) then some (Expr.bin op l r, true) else none
      | _, _ => none
    two.orElse fun _ => forms.uns.findSome? fun (op, form) => (form.against raw []).bind fun held =>
      match (held.lookup "left").bind (exprOf forms) with
      | some (l, true) => some (Expr.un op l, true)
      | _ => none

def other : Cmp → Cmp
  | .lt => .ge | .ge => .lt | .gt => .le | .le => .gt | .eq => .ne | .ne => .eq

/-- The condition of the program that a comparison gives. -/
partial def condOf (forms : Forms) (raw : Raw) : Option Cond :=
  let two := forms.cmps.findSome? fun (op, form) => (form.against raw []).bind fun held =>
    match (held.lookup "left").bind (exprOf forms), (held.lookup "right").bind (exprOf forms) with
    | some (l, ul), some (r, ur) => if ul || ur then some (Cond.cmp op l r) else none
    | _, _ => none
  two.orElse fun _ => (forms.zero.against raw []).bind fun held => (held.lookup "left").bind fun inner =>
    match exprOf forms inner with
    | some (l, true) => some (.unless l)
    | some (_, false) => none
    | none =>
      -- a comparison under the mark is the other comparison
      match condOf forms inner with
      | some (.cmp op l r) => some (.cmp (other op) l r)
      | _ => none

/-- The condition of a branch. A value there is true where it is not 0, in C and in Python. -/
def testOf (forms : Forms) (raw : Raw) : Option Cond :=
  (condOf forms raw).orElse fun _ => match exprOf forms raw with
    | some (e, true) => some (.cmp .ne e (.num 0))
    | _ => none

def Expr.names : Expr → List String
  | .var x => [x]
  | .num _ => []
  | .bin _ l r => Expr.names l ++ Expr.names r
  | .un _ l => Expr.names l

def Cond.names : Cond → List String
  | .cmp _ l r => Expr.names l ++ Expr.names r
  | .unless l => Expr.names l

/-! ## The read -/

/-- A question: a line, and what the tables do not hold there. -/
structure Hole where
  place : Nat
  symbol : String

def Token.shown : Token → String
  | .name word => word
  | .num shown => shown
  | .text value => quoted value
  | .mark word => word
  | .line words => words

/-- The words that no variable has, since one of the languages uses each of them. -/
def reserved : List String :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float",
   "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
   "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "and", "as", "assert",
   "async", "await", "class", "def", "del", "elif", "except", "finally", "from", "global", "import", "in", "is",
   "lambda", "nonlocal", "not", "or", "pass", "raise", "try", "with", "yield", "match", "type", "print", "printf",
   "fputs", "puts", "fprintf", "putchar", "main", "stdin", "stdout", "stderr", "uint32_t", "asm", "typeof", "unix",
   "linux", "range", "answer", "left", "right", "text", "None", "True", "False", "EOF", "NULL", "BUFSIZ"]

/-- The starts of the names that the headers of C define. -/
def headed : List String :=
  ["INT", "UINT", "SEEK_", "L_", "TMP_", "FILE", "FOPEN_", "PTRDIFF_", "SIZE_", "WCHAR_", "WINT_", "SIG_", "PRI", "SCN", "EXIT_",
   "RAND_", "MB_"]

/-- A name that is a variable in each language. -/
def fair (word : String) : Bool :=
  (match word.toList with | c :: rest => c.isAlpha && rest.all inName | [] => false) && !reserved.contains word &&
    !headed.any (fun start => word.startsWith start)

/-- What the reader knows at a statement. `known` holds each variable of the program, and `sure` each one with a value
for every input. `seen` holds each one whose scope is open. `lifted` holds those that a block declares first. -/
structure State where
  rest : List Placed
  known : List String := []
  sure : List String := []
  seen : List String := []
  lifted : List String := []
  holes : List Hole := []
  deriving Inhabited

abbrev Read := StateM State

def askAt (place : Nat) (symbol : String) : Read Unit := modify fun s => { s with holes := s.holes ++ [⟨place, symbol⟩] }

def wordsOf (placed : List Placed) : String := " ".intercalate ((bare placed).map Token.shown)

/-- The tokens up to the end of a statement of C, and those after it. A block in it ends it. -/
def statementOf : Nat → List Placed → List Placed × List Placed
  | _, [] => ([], [])
  | depth, p :: rest =>
    let deeper := p.token == .mark "{" || p.token == .mark "("
    let up := p.token == .mark "}" || p.token == .mark ")"
    if depth == 0 && p.token == .mark "}" then ([], p :: rest)
    else if depth == 0 && p.token == .mark ";" then ([p], rest)
    else if depth == 1 && p.token == .mark "}" then
      match rest with
      | ⟨.name "else", at_⟩ :: more =>
        let (other, after) := statementOf 0 more
        (p :: ⟨.name "else", at_⟩ :: other, after)
      | _ => ([p], rest)
    else
      let (first, after) := statementOf (if deeper then depth + 1 else if up then depth - 1 else depth) rest
      (p :: first, after)

/-- What a form holds at its gaps: the names, the expressions and the text. -/
structure Gaps where
  names : List (String × String) := []
  raws : List (String × Raw) := []
  text : String := ""
  deriving Inhabited

/-- The start of `placed` read against a form. `answer` and `left` are names, `right` is an expression, and a text
that starts with `text` is a text. -/
partial def startsAs (layout : Layout) (form : List Token) (placed : List Placed) (gaps : Gaps) : Option (Gaps × List Placed) :=
  match form, placed with
  | [], rest => some (gaps, rest)
  | .name "right" :: more, _ => (expression layout 1 placed).bind fun (raw, after) =>
    startsAs layout more after { gaps with raws := ("right", raw) :: gaps.raws }
  | .name gap :: more, ⟨.name word, _⟩ :: after =>
    if gap == "answer" || gap == "left" then
      match gaps.names.lookup gap with
      | some before => if before == word then startsAs layout more after gaps else none
      | none => startsAs layout more after { gaps with names := (gap, word) :: gaps.names }
    else if gap == word then startsAs layout more after gaps else none
  | .text "text" :: more, ⟨.text value, _⟩ :: after => startsAs layout more after { gaps with text := value }
  | f :: more, p :: after => if f == p.token then startsAs layout more after gaps else none
  | _, _ => none

/-- A form with its gaps filled, as a source. -/
partial def filled (gaps : Gaps) (form : List Char) : List Char :=
  match form with
  | [] => []
  | '"' :: rest =>
    match readText rest with
    | some (text, after) =>
      let value := String.ofList text
      let whole := if value.startsWith "text" then gaps.text ++ String.ofList (text.drop 4) else value
      (quoted whole).toList ++ filled gaps after
    | none => '"' :: filled gaps rest
  | c :: rest =>
    if inName c then
      let (word, after) := form.span inName
      let name := String.ofList word
      let shown := match gaps.names.lookup name, gaps.raws.lookup name with
        | some other, _ => other
        | none, some raw => raw.shown
        | none, none => name
      shown.toList ++ filled gaps after
    else c :: filled gaps rest

def fillForm (form : String) (gaps : Gaps) : String := String.ofList (filled gaps form.toList)

/-- The defect that `placed` starts with, as the form that takes its place. -/
def mended (language : Language) (placed : List Placed) : Option (List Placed) :=
  let place := (placed.head?.map (·.place)).getD 1
  language.dirty.findSome? fun d =>
    if d.form == "" then none
    else (startsAs language.layout (bare (tokensOf language.layout d.defect)) placed {}).bind fun (gaps, after) =>
      if gaps.text.any (fun c => d.refuses.contains c) then none
      else
        -- an expression that takes the place of a gap keeps its parentheses
        let kept : List (String × Raw) := gaps.raws.map fun held => (held.1, Raw.name ("(" ++ held.2.shown ++ ")"))
        let form := fillForm d.form { gaps with raws := kept }
        some ((tokensOf language.layout form).map (fun p => { p with place := place }) ++ after)

/-- 1 where each name has a value, and else a question for each one that has none. -/
def valued (place : Nat) (names : List String) : Read Bool := do
  let state ← get
  let absent := names.eraseDups.filter fun x => !state.sure.contains x
  for x in absent do askAt place s!"{x}, which has no value on each path to here"
  return absent.isEmpty

def bounded (place : Nat) (safe : Bool) : Read Bool := do
  if !safe then askAt place "a shift whose count is not below 32 for every input"
  return safe

/-- `x` made a variable of the program with a value. In a block, the program gives it 0 before the block. -/
def give (nested : Bool) (x : String) : Read Unit := modify fun s =>
  { s with
    lifted := if nested && !s.known.contains x then s.lifted ++ [x] else s.lifted
    known := if s.known.contains x then s.known else x :: s.known
    sure := if s.sure.contains x then s.sure else x :: s.sure
    seen := if s.seen.contains x then s.seen else x :: s.seen }

/-- The program that gives `x` the value of `raw`. -/
def assigned (forms : Forms) (nested : Bool) (place : Nat) (x : String) (raw : Raw) (truth : Bool) : Read (Option Program) := do
  if !fair x then
    askAt place s!"{x}, which is no name of a variable in each language"
    return none
  let value := if truth then none else (exprOf forms raw).map (·.1)
  match value, condOf forms raw with
  | some e, _ =>
    if !(← valued place (Expr.names e)) || !(← bounded place e.safe) then return none
    give nested x
    return some (.set x e .done)
  | none, some t =>
    if !truth then return none
    if !(← valued place (Cond.names t)) || !(← bounded place t.safe) then return none
    give nested x
    return some (.flag x t .done)
  | none, none => return none

/-- A statement with no block in it, where the tables hold its form. -/
def simple (language : Language) (forms : Forms) (nested : Bool) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let layout := language.layout
  let place := (placed.head?.map (·.place)).getD 1
  let state ← get
  let starts := fun form => startsAs layout (bare (tokensOf layout form)) placed {}
  -- a text to the output
  if let some (gaps, after) := starts (rowOf language "out").probe then
    if questions gaps.text.toList then
      askAt place "a text with ??, which C can read as one character"
      return none
    return some (.text gaps.text .done, after)
  if let some (gaps, after) := starts layout.show_ then
    if let some (e, true) := (gaps.raws.lookup "right").bind (exprOf forms) then
      if !(← valued place (Expr.names e)) || !(← bounded place e.safe) then return none
      return some (.out e .done, after)
  for (op, form) in forms.updates do
    if let some (gaps, after) := starts form then
      if let (some x, some (e, _)) := (gaps.names.lookup "left", (gaps.raws.lookup "right").bind (exprOf forms)) then
        if !(← valued place (x :: Expr.names e)) then return none
        if !state.seen.contains x then return none
        if !(← bounded place (Program.update op x e .done).safe) then return none
        return some (.update op x e .done, after)
  -- a declaration of C, or the first value of a name of Python
  if !layout.block then
    if let some (gaps, after) := starts (forms.word ++ " answer;") then
      if let some x := gaps.names.lookup "answer" then
        if state.seen.contains x then
          askAt place s!"a second {x} where the first is in scope"
          return none
        let made ← assigned forms nested place x (.num 0 true "0u") false
        modify fun s => { s with sure := s.sure.filter (· != x) }
        return made.map (·, after)
    if let some (gaps, after) := starts layout.declare then
      if let (some x, some raw) := (gaps.names.lookup "answer", gaps.raws.lookup "right") then
        if state.seen.contains x then
          askAt place s!"a second {x} where the first is in scope"
          return none
        let made ← assigned forms nested place x raw false
        let made ← if made.isNone && (exprOf forms raw).isNone then assigned forms nested place x raw true else pure made
        return made.map (·, after)
  if layout.truth != layout.assign then
    if let some (gaps, after) := starts layout.truth then
      if let (some x, some raw) := (gaps.names.lookup "answer", gaps.raws.lookup "right") then
        return (← assigned forms nested place x raw true).map (·, after)
  if let some (gaps, after) := starts layout.assign then
    if let (some x, some raw) := (gaps.names.lookup "answer", gaps.raws.lookup "right") then
      if !layout.block && !state.seen.contains x then
        askAt place s!"{x}, which no declaration in scope gives"
        return none
      let made ← assigned forms nested place x raw false
      let made ← if made.isNone && !layout.block && (exprOf forms raw).isNone then assigned forms nested place x raw true else pure made
      return made.map (·, after)
  return none

/-- The test of a branch or of a loop. -/
def tested (forms : Forms) (place : Nat) (raw : Raw) : Read (Option Cond) := do
  match testOf forms raw with
  | none => return none
  | some t =>
    if !(← valued place (Cond.names t)) || !(← bounded place t.safe) then return none
    return some t

/-- The program of `parts` with the variables that its blocks declare first, each given 0 before it. -/
def raised (nested : Bool) (part : Program) : Read Program := do
  let state ← get
  if nested || state.lifted.isEmpty then return part
  set { state with lifted := [] }
  return state.lifted.foldr (fun x rest => .set x (.num 0) rest) part

/-- A block read in a scope of its own. Its variables keep their place in the program. -/
def inScope {α : Type} (body : Read α) : Read α := do
  let before ← get
  let made ← body
  modify fun s => { s with seen := before.seen }
  return made

/-! ### The statements of C -/

/-- The statement that `placed` starts with, as a question. -/
def asked (language : Language) (placed : List Placed) (mark : Nat) : Read Program := do
  let (first, after) := statementOf 0 placed
  -- a statement that asked for a part of itself asks no more
  if (← get).holes.length == mark then
    askAt ((placed.head?.map (·.place)).getD 1) (wordsOf (first.take 24))
  modify fun s => { s with rest := if first.isEmpty then placed.drop 1 else after }
  -- the names that the statement declares cause no question of their own
  let word := (rowOf language "word").side.word
  for (type_, name) in first.zip (first.drop 1) do
    if let (.name one, .name x) := (type_.token, name.token) then
      if one == word then
        modify fun s => { s with sure := x :: s.sure, seen := x :: s.seen, known := x :: s.known }
  return .done

mutual

partial def statementC (language : Language) (forms : Forms) (nested : Bool) (depth : Nat) : Read Program := do
  let placed := (← get).rest
  let place := (placed.head?.map (·.place)).getD 1
  let mark := (← get).holes.length
  match placed with
  | ⟨.mark ";", _⟩ :: after => modify ({ · with rest := after }); return .done
  | ⟨.mark "{", _⟩ :: after =>
    modify ({ · with rest := after })
    raised nested (← inScope (blockC language forms true))
  | ⟨.name "if", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    if let some (raw, ⟨.mark ")", _⟩ :: body) := expression language.layout 1 after then
      if let some t ← tested forms place raw then
        modify ({ · with rest := body })
        let sure := (← get).sure
        let yes ← inScope (statementC language forms true 0)
        let sureYes := (← get).sure
        modify ({ · with sure := sure })
        let no ← match (← get).rest with
          | ⟨.name "else", _⟩ :: rest => do
            modify ({ · with rest := rest })
            inScope (statementC language forms true 0)
          | _ => pure .done
        modify fun s => { s with sure := s.sure.filter sureYes.contains }
        return ← raised nested (.branch t yes no .done)
    asked language placed mark
  | ⟨.name "while", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    if let some (raw, ⟨.mark ")", _⟩ :: body) := expression language.layout 1 after then
      if let some t ← tested forms place raw then
        modify ({ · with rest := body })
        let sure := (← get).sure
        let made ← inScope (statementC language forms true 0)
        modify ({ · with sure := sure })
        return ← raised nested (.loop t made .done)
    asked language placed mark
  | ⟨.name "for", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    -- the first part, the test, and the last part, which runs after the body
    let made ← inScope do
      modify ({ · with rest := after })
      let first ← statementC language forms true 0
      if let some (raw, ⟨.mark ";", _⟩ :: rest) := expression language.layout 1 (← get).rest then
        if let some t ← tested forms place raw then
          let (step, body) := stepOf 0 rest
          modify ({ · with rest := body })
          let sure := (← get).sure
          let inner ← inScope (statementC language forms true 0)
          let left := (← get).rest
          let last ← if step.isEmpty then pure Program.done else do
            modify ({ · with rest := step ++ [⟨.mark ";", place⟩] })
            let last ← statementC language forms true 0
            if !(← get).rest.isEmpty then askAt place (wordsOf step)
            pure last
          modify ({ · with rest := left, sure := sure })
          return some (first.append (.loop t (inner.append last) .done))
      return none
    match made with
    | some program => raised nested program
    | none => asked language placed mark
  | _ =>
    match ← simple language forms nested placed with
    | some (program, after) =>
      modify ({ · with rest := after })
      return program
    | none =>
      if (← get).holes.length == mark && depth < 6 then
        if let some again := mended language placed then
          modify ({ · with rest := again })
          return ← statementC language forms nested (depth + 1)
      asked language placed mark

/-- The tokens of the last part of a `for`, up to its parenthesis, and those after it. -/
partial def stepOf (depth : Nat) : List Placed → List Placed × List Placed
  | [] => ([], [])
  | p :: rest =>
    if p.token == .mark ")" && depth == 0 then ([], rest)
    else
      let next := if p.token == .mark "(" then depth + 1 else if p.token == .mark ")" then depth - 1 else depth
      let (first, after) := stepOf next rest
      (p :: first, after)

/-- The statements up to the brace that closes the block. -/
partial def blockC (language : Language) (forms : Forms) (nested : Bool) : Read Program := do
  match (← get).rest with
  | [] =>
    askAt 1 "a block that does not close"
    return .done
  | ⟨.mark "}", _⟩ :: after => modify ({ · with rest := after }); return .done
  | ⟨.name "return", _⟩ :: ⟨.num "0", _⟩ :: ⟨.mark ";", _⟩ :: ⟨.mark "}", place⟩ :: after =>
    if nested then
      let _ ← asked language (← get).rest (← get).holes.length
      return (← blockC language forms nested)
    modify ({ · with rest := ⟨.mark "}", place⟩ :: after })
    blockC language forms nested
  | _ =>
    let first ← statementC language forms nested 0
    return first.append (← blockC language forms nested)

end

/-- The rest of `placed` after the head of the program. -/
def headC (language : Language) (placed : List Placed) : Option (List Placed) :=
  let program := (rowOf language "program").side.word
  let heads := language.layout.head :: (language.dirty.filter (·.symbol == program)).map (·.defect)
  heads.findSome? fun head =>
    let form := bare (tokensOf language.layout head) ++ [.mark "{"]
    if bare (placed.take form.length) == form then some (placed.drop form.length) else none

/-- The lines that a source of C can start with. -/
def includes (language : Language) : List Token :=
  bare (tokensOf language.layout "#include <stdio.h>\n#include <stdint.h>\n") ++
    (language.dirty.filter (·.defect.startsWith "#")).flatMap (fun d => bare (tokensOf language.layout d.defect))

def programC (language : Language) (forms : Forms) : Read Program := do
  let placed := (← get).rest
  let isLine := fun (p : Placed) => match p.token with | .line _ => true | _ => false
  for p in placed.filter isLine do
    if !(includes language).contains p.token then askAt p.place (Token.shown p.token)
  let isStdio := fun (p : Placed) => p.token == .line "#include<stdio.h>"
  if !placed.any isStdio then askAt 1 "a source with no #include <stdio.h>"
  let body := placed.filter (fun p => !isLine p)
  match headC language body with
  | none =>
    askAt ((body.head?.map (·.place)).getD 1) (wordsOf ((body.takeWhile (·.token != .mark "{")).take 24))
    return .done
  | some rest =>
    modify ({ · with rest := rest })
    let program ← blockC language forms false
    let after := (← get).rest
    if !after.isEmpty then askAt ((after.head?.map (·.place)).getD 1) (wordsOf (after.take 24))
    return program

/-! ### The statements of Python -/

/-- A line of Python: its margin and its tokens. -/
structure Line where
  margin : Nat
  words : List Placed
  deriving Inhabited

def linesOf (layout : Layout) (source : String) : List Line :=
  (((source.replace "\r" "").splitOn "\n").zipIdx 1).filterMap fun (line, place) =>
    let words := (tokensOf layout line).map fun p => { p with place := place }
    let margin := line.toList.takeWhile (fun c => c == ' ' || c == '\t')
    if words.isEmpty then none
    else some ⟨margin.length, if margin.contains '\t' then ⟨.mark "a tab in the margin of", place⟩ :: words else words⟩

/-- The lines of the block that is deeper than `margin`, and those after it. -/
def deeper (margin : Nat) (lines : List Line) : List Line × List Line := lines.span (margin < ·.margin)

mutual

/-- The lines of a block, each at the margin of the first. -/
partial def blockPython (language : Language) (forms : Forms) (nested : Bool) (lines : List Line) : Read Program := do
  match lines with
  | [] => return .done
  | first :: _ =>
    let rec go : List Line → Read Program := fun lines => do
      match lines with
      | [] => return .done
      | line :: rest =>
        let place := (line.words.head?.map (·.place)).getD 1
        if line.margin != first.margin then
          askAt place ("a margin of its own before " ++ wordsOf (line.words.take 24))
          return ← go rest
        let (program, after) ← statementPython language forms nested 0 line rest
        return program.append (← go after)
    go lines

partial def statementPython (language : Language) (forms : Forms) (nested : Bool) (depth : Nat) (line : Line) (rest : List Line) :
    Read (Program × List Line) := do
  let place := (line.words.head?.map (·.place)).getD 1
  let mark := (← get).holes.length
  let (body, after) := deeper line.margin rest
  let question : Read (Program × List Line) := do
    if (← get).holes.length == mark then askAt place (wordsOf (line.words.take 24))
    return (.done, after)
  let testAnd := fun (words : List Placed) => do
    match expression language.layout 1 words with
    | some (raw, [⟨.mark ":", _⟩]) => if body.isEmpty then pure none else tested forms place raw
    | _ => pure none
  match line.words with
  | [⟨.name "pass", _⟩] => if body.isEmpty then return (.done, after) else question
  | ⟨.name "if", _⟩ :: words =>
    match ← testAnd words with
    | none => question
    | some t =>
      let sure := (← get).sure
      let yes ← blockPython language forms true body
      let sureYes := (← get).sure
      modify ({ · with sure := sure })
      let (no, after) ← match after with
        | ⟨margin, [⟨.name "else", _⟩, ⟨.mark ":", at_⟩]⟩ :: more =>
          if margin != line.margin then pure (Program.done, after)
          else
            let (other, last) := deeper line.margin more
            if other.isEmpty then askAt at_ "else :"
            let no ← blockPython language forms true other
            pure (no, last)
        | _ => pure (Program.done, after)
      modify fun s => { s with sure := s.sure.filter sureYes.contains }
      return (← raised nested (.branch t yes no .done), after)
  | ⟨.name "while", _⟩ :: words =>
    match ← testAnd words with
    | none => question
    | some t =>
      let sure := (← get).sure
      let made ← blockPython language forms true body
      modify ({ · with sure := sure })
      return (← raised nested (.loop t made .done), after)
  | _ =>
    if !body.isEmpty then return ← question
    match ← simple language forms nested line.words with
    | some (program, []) => return (← raised nested program, after)
    | some (_, _) => question
    | none =>
      if (← get).holes.length == mark && depth < 6 then
        if let some again := mended language line.words then
          return ← statementPython language forms nested (depth + 1) { line with words := again } rest
      question

end

/-- The program of a source, or each question that the source has. -/
def read (language : Language) (source : String) : Except (List String) Program :=
  let forms := formsOf language
  let placed := if language.layout.block then [] else tokensOf language.layout source
  let act : Read Program :=
    if language.layout.block then do
      let lines := linesOf language.layout source
      if let some first := lines.head? then
        if first.margin != 0 then askAt 1 "a margin before the first line"
      blockPython language forms false lines
    else programC language forms
  let (program, state) := act.run { rest := placed }
  match state.holes with
  | [] => .ok program
  | holes => .error (holes.map fun h => s!"line {h.place}: {language.name} has no symbol for {h.symbol}")

/-- 1 where the source reads as the program. -/
def reads (language : Language) (source : String) (program : Program) : Bool :=
  match read language source with
  | .ok other => decide (other = program)
  | .error _ => false

/-! ## The write -/

def Forms.raw (forms : Forms) (layout : Layout) : Expr → Raw
  | .var x => .name x
  | .num n => .num n true (toString n ++ layout.number)
  | .bin op left right =>
    ((forms.bins.lookup op).getD default).fill fun gap =>
      if gap == "left" then forms.raw layout left else forms.raw layout right
  | .un op left => ((forms.uns.lookup op).getD default).fill fun _ => forms.raw layout left

def Forms.test (forms : Forms) (layout : Layout) : Cond → Raw
  | .cmp op left right =>
    ((forms.cmps.lookup op).getD default).fill fun gap =>
      if gap == "left" then forms.raw layout left else forms.raw layout right
  | .unless left => forms.zero.fill fun _ => forms.raw layout left

/-- The lines of a program after the margin `margin`. `known` holds the variables that C declared before it. The answer
holds them after it too. -/
def linesFrom (language : Language) (forms : Forms) (margin : String) : Program → List String → List String × List String
  | .done, known => ([], known)
  | .set x e rest, known =>
    let form := if known.contains x then language.layout.assign else language.layout.declare
    let line := fillForm form { names := [("answer", x)], raws := [("right", forms.raw language.layout e)] }
    let (lines, after) := linesFrom language forms margin rest (x :: known)
    ((margin ++ line) :: lines, after)
  | .flag x t rest, known =>
    let form := if known.contains x || language.layout.block then language.layout.truth else language.layout.declare
    let line := fillForm form { names := [("answer", x)], raws := [("right", forms.test language.layout t)] }
    let (lines, after) := linesFrom language forms margin rest (x :: known)
    ((margin ++ line) :: lines, after)
  | .update op x e rest, known =>
    let line := fillForm ((forms.updates.lookup op).getD "") { names := [("left", x)], raws := [("right", forms.raw language.layout e)] }
    let (lines, after) := linesFrom language forms margin rest known
    ((margin ++ line) :: lines, after)
  | .out e rest, known =>
    let line := fillForm language.layout.show_ { raws := [("right", forms.raw language.layout e)] }
    let (lines, after) := linesFrom language forms margin rest known
    ((margin ++ line) :: lines, after)
  | .text t rest, known =>
    let line := fillForm (rowOf language "out").probe { text := t }
    let (lines, after) := linesFrom language forms margin rest known
    ((margin ++ line) :: lines, after)
  | .branch t yes no rest, known =>
    let test := (forms.test language.layout t).shown
    let (first, known) := linesFrom language forms (margin ++ "    ") yes known
    let (second, known) := linesFrom language forms (margin ++ "    ") no known
    let (lines, after) := linesFrom language forms margin rest known
    let whole := if language.layout.block then
        [margin ++ "if " ++ test ++ ":"] ++ (if first.isEmpty then [margin ++ "    pass"] else first) ++
          (if no = .done then [] else [margin ++ "else:"] ++ (if second.isEmpty then [margin ++ "    pass"] else second))
      else
        [margin ++ "if (" ++ test ++ ")", margin ++ "{"] ++ first ++ [margin ++ "}"] ++
          (if no = .done then [] else [margin ++ "else", margin ++ "{"] ++ second ++ [margin ++ "}"])
    (whole ++ lines, after)
  | .loop t body rest, known =>
    let test := (forms.test language.layout t).shown
    let (first, known) := linesFrom language forms (margin ++ "    ") body known
    let (lines, after) := linesFrom language forms margin rest known
    let whole := if language.layout.block then
        [margin ++ "while " ++ test ++ ":"] ++ (if first.isEmpty then [margin ++ "    pass"] else first)
      else [margin ++ "while (" ++ test ++ ")", margin ++ "{"] ++ first ++ [margin ++ "}"]
    (whole ++ lines, after)

/-- The canonical source of a program. -/
def write (language : Language) (program : Program) : String :=
  let forms := formsOf language
  let whole := fun (lines : List String) => String.join (lines.map (· ++ "\n"))
  if language.layout.block then whole (linesFrom language forms "" program []).1
  else
    let words := if program.words.contains "word" then "#include <stdint.h>\n" else ""
    words ++ "#include <stdio.h>\n\n" ++ language.layout.head ++ "\n{\n" ++
      whole (linesFrom language forms "    " program []).1 ++ "    return 0;\n}\n"

/-! ## The translation -/

/-- Each refusal of the lift for the bridge words that a program uses. -/
def refused (crossings : List LngLift.Crossing) (source target : Language) (program : Program) : List String :=
  ("program" :: program.words).eraseDups.flatMap fun word =>
    match LngLift.lift crossings (source.rows.map (·.side)) (target.rows.map (·.side)) source.name target.name word with
    | .error refusals => refusals
    | .ok j => if (target.rows.getD j default).side.transpiler == word then [] else [s!"{word} lifts to another row"]

/-- The source in the language of `target`, or each question and each refusal. -/
def translate (crossings : List LngLift.Crossing) (source target : Language) (text : String) : Except (List String) String :=
  match faults source ++ faults target with
  | [] =>
    match read source text with
    | .error questions => .error questions
    | .ok program =>
      match refused crossings source target program ++ refused crossings target source program with
      | [] =>
        if program.safe && reads target (write target program) program && reads source (write source program) program then
          .ok (write target program)
        else .error [s!"the {target.name} of this source does not read back as the same program"]
      | refusals => .error refusals
  | wrong => .error wrong

end LngText
