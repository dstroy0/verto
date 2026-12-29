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

/-- How a language holds its statements. A `block` language takes its blocks from the margin of each line. The names
`left` and `right` in a form are its gaps. -/
structure Layout where
  block : Bool
  head : String
  showWord : String
  showInt : String
  toWord : String
  toInt : String
  deriving Inhabited

/-- The layout of each language that this module reads and writes. -/
def layoutOf : String → Option Layout
  | "c" => some ⟨false, "int main(void)", "printf(\"%u\\n\", right);", "printf(\"%d\\n\", right);", "(uint32_t)left",
      "(int32_t)left"⟩
  | "python" => some ⟨true, "", "print(right)", "print(right)", "left & 0xffffffff", "ctypes.c_int32(left).value"⟩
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

def tokensOf (block : Bool) (source : String) : List Placed := tokensFrom block 1 source.toList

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

/-- A language: its canonical table, the table of its operators on signed words, its dirty table and its layout. -/
structure Language where
  name : String
  rows : List Row
  signed : List Row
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
def rowIn (rows : List Row) (word : String) : Row := (rows.find? (·.side.transpiler == word)).getD default

def rowOf (language : Language) (word : String) : Row := rowIn language.rows word

/-- The word of a language for a type. -/
def typeWord (language : Language) (t : Ty) : String := (rowOf language t.word_).side.word

/-- The faults of a dirty table against its canonical table: the three laws of a defect legend. -/
def faults (language : Language) : List String :=
  let symbols := (language.rows ++ language.signed).map (·.side.word)
  let form := fun text => bare (tokensOf language.layout.block text)
  let canonical := [language.layout.head, language.layout.showWord, language.layout.showInt].map form
    ++ (language.rows ++ language.signed).map (fun r => form r.probe)
  let defects := language.dirty.map (fun d => form d.defect)
  language.dirty.filterMap fun d =>
    if canonical.contains (form d.defect) then some s!"{language.name}'s defect {d.defect} is canonical"
    else if !symbols.contains d.symbol then
      some s!"{language.name}'s defect {d.defect} stands for {d.symbol}, which is no symbol"
    else if defects.count (form d.defect) != 1 then some s!"{language.name}'s defect {d.defect} has two rows"
    else none

/-! ## Expressions as a source holds them -/

/-- What the reader of expressions knows of a language: its blocks, and the words of each type, the longest first. -/
structure Syntax_ where
  block : Bool
  types : List (List Token × Ty)
  deriving Inhabited

def syntaxOf (language : Language) : Syntax_ :=
  let form := fun text => bare (tokensOf language.layout.block text)
  let words := [Ty.word, Ty.int].flatMap fun t =>
    let word := typeWord language t
    (form word, t) :: (language.dirty.filter (fun d => d.symbol == word && d.form == word)).map fun d => (form d.defect, t)
  ⟨language.layout.block, words.mergeSort (fun a b => b.1.length ≤ a.1.length)⟩

/-- An expression by its marks. A number has its value, 1 where C reads it as unsigned, and its text. A call holds its
arguments as one `arg` after another up to `none`. -/
inductive Raw
  | name (word : String)
  | num (value : Nat) (unsigned : Bool) (shown : String)
  | bin (mark : String) (left right : Raw)
  | un (mark : String) (left : Raw)
  | pick (block : Bool) (test yes no : Raw)
  | call (name : String) (args : Raw)
  | arg (first rest : Raw)
  | none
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
def numberOf (block : Bool) (shown : String) : Option Raw :=
  let word := shown.toList
  let suffixed := !block && (word.getLast? == some 'u' || word.getLast? == some 'U')
  let body := if suffixed then word.dropLast else word
  let (hex, value) := match body with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (true, digits 16 rest)
    | ['0'] => (false, some 0)
    | '0' :: _ => (false, none)
    | _ => (false, digits 10 body)
  match value with
  | some n =>
    -- C 6.4.4.1: with no suffix, a number is an int up to 2^31. Past it, one of base 16 has no sign, and one of
    -- base 10 is wider than a word
    if block || suffixed || (hex && 2147483648 ≤ n) then if n < 4294967296 then some (.num n true shown) else none
    else if n < 2147483648 then some (.num n false shown) else none
  | none => none

/-- How tight each mark holds its two sides, the tightest highest. The two languages differ. -/
def tight (block : Bool) (mark : String) : Option Nat :=
  let level := fun (groups : List (List String)) =>
    (groups.zipIdx 1).findSome? fun (group, at_) => if group.contains mark then some at_ else none
  if block then
    level [["or"], ["and"], [], ["<", "<=", ">", ">=", "==", "!="], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"],
      ["*", "//", "%", "/"]]
  else level [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", "<=", ">", ">="], ["<<", ">>"], ["+", "-"],
      ["*", "/", "%"]]

/-- The type that `placed` starts with, and the tokens after it. -/
def typeAt (types : List (List Token × Ty)) (placed : List Placed) : Option (Ty × List Placed) :=
  types.findSome? fun (form, t) =>
    if !form.isEmpty && bare (placed.take form.length) == form then some (t, placed.drop form.length) else none

def markOf : Token → Option String
  | .mark word => some word
  | .name "and" => some "and"
  | .name "or" => some "or"
  | _ => none

mutual

/-- An operand: a name, a number, a call, an operand under a mark, or an expression in parentheses. -/
partial def operand (syntax_ : Syntax_) (source : List Placed) : Option (Raw × List Placed) :=
  match source with
  | ⟨.name "not", _⟩ :: rest =>
    -- Python's not holds less than a comparison, and so it takes a whole comparison
    if syntax_.block then (binary syntax_ 4 rest).map fun (raw, after) => (.un "not" raw, after) else none
  | ⟨.name "ctypes", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "c_int32", _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    match expression syntax_ rest with
    | some (raw, ⟨.mark ")", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "value", _⟩ :: after) =>
      if syntax_.block then some (.un "ctypes.c_int32" raw, after) else none
    | _ => none
  | ⟨.name "math", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "fmod", _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    if syntax_.block then (arguments syntax_ rest).map fun (args, after) => (.call "math.fmod" args, after) else none
  | ⟨.name word, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    (arguments syntax_ rest).map fun (args, after) =>
      match syntax_.block, word, args with
      | true, "abs", .arg only .none => (.un "abs" only, after)
      | true, "int", .arg only .none => (.un "int" only, after)
      | _, _, _ => (.call word args, after)
  | ⟨.name word, _⟩ :: rest => some (.name word, rest)
  | ⟨.num shown, _⟩ :: rest => (numberOf syntax_.block shown).map (·, rest)
  | ⟨.mark "(", _⟩ :: ⟨.name "int64_t", _⟩ :: ⟨.mark ")", _⟩ :: rest =>
    if syntax_.block then none else (operand syntax_ rest).map fun (raw, after) => (.un "(int64_t)" raw, after)
  | ⟨.mark "(", _⟩ :: rest =>
    match if syntax_.block then none else typeAt syntax_.types rest with
    | some (t, ⟨.mark ")", _⟩ :: after) =>
      (operand syntax_ after).map fun (raw, after) => (.un (if t == .word then "(uint32_t)" else "(int32_t)") raw, after)
    | some _ => none
    | none =>
      match expression syntax_ rest with
      | some (raw, ⟨.mark ")", _⟩ :: after) => some (raw, after)
      | _ => none
  | ⟨.mark mark, _⟩ :: rest =>
    if mark == "-" || mark == "~" || (mark == "!" && !syntax_.block) then
      (operand syntax_ rest).map fun (raw, after) => (.un mark raw, after)
    else none
  | _ => none

/-- The arguments up to the parenthesis that closes them. -/
partial def arguments (syntax_ : Syntax_) (source : List Placed) : Option (Raw × List Placed) :=
  match source with
  | ⟨.mark ")", _⟩ :: after => some (.none, after)
  | _ =>
    match expression syntax_ source with
    | some (raw, ⟨.mark ")", _⟩ :: after) => some (.arg raw .none, after)
    | some (raw, ⟨.mark ",", _⟩ :: rest) => (arguments syntax_ rest).map fun (more, after) => (.arg raw more, after)
    | _ => none

/-- The expression whose marks hold at `floor` or tighter. -/
partial def binary (syntax_ : Syntax_) (floor : Nat) (source : List Placed) : Option (Raw × List Placed) :=
  (operand syntax_ source).bind fun (left, rest) => tail syntax_ floor left rest

/-- The marks and operands after `left`. Python joins two comparisons in a row, which C does not. -/
partial def tail (syntax_ : Syntax_) (floor : Nat) (left : Raw) (source : List Placed) : Option (Raw × List Placed) :=
  match source with
  | p :: rest =>
    match (markOf p.token).bind fun mark => (tight syntax_.block mark).map (mark, ·) with
    | none => some (left, source)
    | some (mark, level) =>
      if level < floor then some (left, source)
      else
        (binary syntax_ (level + 1) rest).bind fun (right, after) =>
          let chained := syntax_.block && level == 4 && ((after.head?.bind (markOf ·.token)).bind (tight true)) == some 4
          if chained then none else tail syntax_ floor (.bin mark left right) after
  | _ => some (left, source)

/-- A whole expression, with the choice of two values. -/
partial def expression (syntax_ : Syntax_) (source : List Placed) : Option (Raw × List Placed) :=
  (binary syntax_ 1 source).bind fun (first, rest) =>
    match rest with
    | ⟨.mark "?", _⟩ :: rest =>
      if syntax_.block then none
      else match expression syntax_ rest with
        | some (yes, ⟨.mark ":", _⟩ :: rest) => (expression syntax_ rest).map fun (no, after) => (.pick false first yes no, after)
        | _ => none
    | ⟨.name "if", _⟩ :: rest =>
      if !syntax_.block then some (first, ⟨.name "if", 0⟩ :: rest)
      else match binary syntax_ 1 rest with
        | some (test, ⟨.name "else", _⟩ :: rest) => (expression syntax_ rest).map fun (no, after) => (.pick true test first no, after)
        | _ => none
    | _ => some (first, rest)

end

mutual

/-- The expression as a source holds it. A name, a number and a call have no parentheses there, and
each other operand has them. -/
partial def Raw.shown : Raw → String
  | .name word => word
  | .num _ _ shown => shown
  | .bin mark left right => left.side ++ " " ++ mark ++ " " ++ right.side
  | .un "abs" left => "abs(" ++ left.shown ++ ")"
  | .un "int" left => "int(" ++ left.shown ++ ")"
  | .un "ctypes.c_int32" left => "ctypes.c_int32(" ++ left.shown ++ ").value"
  | .un mark left => mark ++ (if mark == "not" then " " else "") ++ left.side
  | .pick false test yes no => test.side ++ " ? " ++ yes.side ++ " : " ++ no.side
  | .pick true test yes no => yes.side ++ " if " ++ test.side ++ " else " ++ no.side
  | .call f args => f ++ "(" ++ ", ".intercalate args.list ++ ")"
  | .arg first _ => first.shown
  | .none => ""

partial def Raw.side : Raw → String
  | .bin mark left right => "(" ++ (Raw.bin mark left right).shown ++ ")"
  | .pick block test yes no => "(" ++ (Raw.pick block test yes no).shown ++ ")"
  | .un mark left =>
    if mark == "abs" || mark == "int" || mark == "ctypes.c_int32" then (Raw.un mark left).shown
    else "(" ++ (Raw.un mark left).shown ++ ")"
  | raw => raw.shown

partial def Raw.list : Raw → List String
  | .arg first rest => first.shown :: rest.list
  | _ => []

end

/-- `raw` read against the form `form`, whose names `left` and `right` are gaps. -/
def Raw.against : Raw → Raw → List (String × Raw) → Option (List (String × Raw))
  | .name word, raw, held =>
    match held.lookup word with
    | some before => if before == raw then some held else Option.none
    | Option.none => some ((word, raw) :: held)
  | .num n _ _, .num m _ _, held => if n == m then some held else Option.none
  | .bin f l r, .bin g l' r', held => if f == g then (l.against l' held).bind (r.against r') else Option.none
  | .un f l, .un g l', held => if f == g then l.against l' held else Option.none
  | .pick b t y n, .pick b' t' y' n', held =>
    if b == b' then ((t.against t' held).bind (y.against y')).bind (n.against n') else Option.none
  | .call f a, .call g a', held => if f == g then a.against a' held else Option.none
  | .arg f r, .arg f' r', held => (f.against f' held).bind (r.against r')
  | .none, .none, held => some held
  | _, _, _ => Option.none

/-- The form with an expression in each gap. -/
def Raw.fill (gaps : String → Raw) : Raw → Raw
  | .name word => gaps word
  | .bin mark left right => .bin mark (left.fill gaps) (right.fill gaps)
  | .un mark left => .un mark (left.fill gaps)
  | .pick block test yes no => .pick block (test.fill gaps) (yes.fill gaps) (no.fill gaps)
  | .call f args => .call f (args.fill gaps)
  | .arg first rest => .arg (first.fill gaps) (rest.fill gaps)
  | raw => raw

/-- How many times a form holds a gap. -/
def Raw.holds (gap : String) : Raw → Nat
  | .name word => if word == gap then 1 else 0
  | .bin _ l r | .arg l r => l.holds gap + r.holds gap
  | .un _ l | .call _ l => l.holds gap
  | .pick _ t a b => t.holds gap + a.holds gap + b.holds gap
  | _ => 0

/-- The forms of a language, each read once from the probe of its row. -/
structure Forms where
  syntax_ : Syntax_
  bins : List (Bin × Raw)
  uns : List (Un × Raw)
  cmps : List (Cmp × Raw)
  zero : Raw
  binsInt : List (Bin × Raw)
  unsInt : List (Un × Raw)
  updates : List (Bin × String)
  toWord : Raw
  toInt : Raw
  deriving Inhabited

/-- What the probe of the row for `word` gives `answer`. -/
def formIn (syntax_ : Syntax_) (rows : List Row) (word : String) : Raw :=
  match tokensOf syntax_.block (rowIn rows word).probe with
  | _ :: _ :: rest => ((expression syntax_ rest).map (·.1)).getD (.name "")
  | _ => .name ""

/-- The probe of a compound assignment up to the part that reads its answer. -/
def updateOf (language : Language) (word : String) : String :=
  let probe := (rowOf language word).probe
  match probe.splitOn "answer = left" with
  | [] => probe
  | first :: _ => String.ofList ((first.toList.reverse.dropWhile (fun c => c == ' ' || (c == ';' && language.layout.block))).reverse)

def formsOf (language : Language) : Forms :=
  let syntax_ := syntaxOf language
  let read := fun text => ((expression syntax_ (tokensOf syntax_.block text)).map (·.1)).getD (.name "")
  { syntax_ := syntax_
    bins := Bin.all.map fun op => (op, formIn syntax_ language.rows op.word)
    uns := Un.all.map fun op => (op, formIn syntax_ language.rows op.word)
    cmps := Cmp.all.map fun op => (op, formIn syntax_ language.rows op.word)
    zero := formIn syntax_ language.rows "unless"
    binsInt := Bin.all.map fun op => (op, formIn syntax_ language.signed op.word)
    unsInt := Un.all.map fun op => (op, formIn syntax_ language.signed op.word)
    updates := Bin.all.map fun op => (op, updateOf language op.assign)
    toWord := read language.layout.toWord
    toInt := read language.layout.toInt }

/-! ## An expression to the program -/

/-- What the reader knows of the names in an expression. -/
structure Names where
  types : List (String × Ty)
  functions : List Function
  deriving Inhabited

/-- An expression, and 1 where its place gives its type: a number of Python, or a comparison there. The error is a
question, and it is empty where the tables do not hold the expression. -/
abbrev Made := Except String (Expr × Bool)

def condition : Expr → Bool
  | .cmp .. | .unless _ | .both .. | .either .. => true
  | _ => false

def wrapInt (n : Int) : Int := n.bmod 4294967296

/-- The expression in the type `t`. The two languages write some values of one type in the same way, and each such
value takes one form here. -/
def castTo (t : Ty) (e : Expr) : Expr :=
  if e.type == t then e
  else match t, e with
    | .word, .num _ n => .num .word (n.emod 4294967296)
    | .int, .num _ n => .num .int (wrapInt n)
    | .int, .cast .word e => if e.type == .int then e else .cast .int (.cast .word e)
    | .word, .cast .int e => if e.type == .word then e else .cast .word (.cast .int e)
    | .int, .bin op .word (.cast .word a) (.cast .word b) =>
      if a.type == .int && b.type == .int && (op == .add || op == .sub || op == .mul) then .bin op .int a b
      else .cast .int e
    | .int, .bin .sub .word (.num _ 0) (.cast .word a) => if a.type == .int then .un .neg .int a else .cast .int e
    | .int, .un .neg .word (.cast .word a) => if a.type == .int then .un .neg .int a else .cast .int e
    | .int, .bin .shl .word (.cast .word a) n => if a.type == .int then .bin .shl .int a n else .cast .int e
    | _, _ => .cast t e

def other : Cmp → Cmp
  | .lt => .ge | .ge => .lt | .gt => .le | .le => .gt | .eq => .ne | .ne => .eq

/-- The expression as a condition. A value there is true where it is not 0, in C and in Python. -/
def tested (e : Expr) : Expr :=
  if condition e then e
  else match e with
    | .num _ n => if 0 ≤ n then .cmp .ne .word (.num .word n) (.num .word 0) else .cmp .ne .int e (.num .int 0)
    | _ => .cmp .ne e.type e (.num e.type 0)

def negated : Expr → Expr
  | .cmp op t l r => .cmp (other op) t l r
  | e => .unless e

/-- The count of a shift that is below 32 for every input. C gives a value only there, and the relations of the ladder
read a count modulo 32. -/
def counted (e : Expr) : Expr :=
  let e := match e with | .num _ n => .num .word (n.emod 4294967296) | e => e
  if below e then e else .bin .bitand e.type e (.num e.type 31)

/-- An operator of C on two values, after the conversions of C11 6.3.1.8. -/
def joined (op : Bin) (l r : Expr) : Expr :=
  if op.shifts then .bin op l.type l (counted r)
  else if l.type == .int && r.type == .int then .bin op .int l r
  else .bin op .word (castTo .word l) (castTo .word r)

def argumentsOf : Expr → List Expr
  | .arg first rest => first :: argumentsOf rest
  | _ => []

def argumentChain : List Expr → Expr
  | [] => .none
  | first :: rest => .arg first (argumentChain rest)

partial def rawArguments : Raw → List Raw
  | .arg first rest => first :: rawArguments rest
  | _ => []

/-- A call with its arguments, where `convert` takes an argument to the type of its parameter. -/
def callOf (names : Names) (convert : Ty → Expr × Bool → Except String Expr) (name : String) (args : List (Expr × Bool)) :
    Except String (Function × Expr) :=
  match called names.functions name with
  | none => .error s!"the function {name}"
  | some f =>
    if f.parameters.length != args.length then .error s!"{name} with {args.length} arguments"
    else do
      let made ← (f.parameters.zip args).mapM fun (p, a) => convert p.2 a
      return (f, argumentChain made)

/-- An expression of C. Each value there has one type. -/
partial def exprC (forms : Forms) (names : Names) (raw : Raw) : Except String Expr := do
  -- the forms on signed words come first, since they hold the others in them
  for (op, form) in forms.binsInt do
    if let some held := form.against raw [] then
      if let (some l, some r) := (held.lookup "left", held.lookup "right") then
        if let (.ok l, .ok r) := (exprC forms names l, exprC forms names r) then
          if l.type == .int && (op.shifts || r.type == .int) then
            return .bin op .int l (if op.shifts then counted r else r)
  for (op, form) in forms.unsInt do
    if let some held := form.against raw [] then
      if let some l := held.lookup "left" then
        if let .ok l := exprC forms names l then
          if l.type == .int then return minus op l
  match raw with
  | .name x => return .var ((names.types.lookup x).getD .word) x
  | .num n unsigned _ => return .num (if unsigned then .word else .int) n
  | .un "(uint32_t)" l => return castTo .word (← exprC forms names l)
  | .un "(int32_t)" l => return castTo .int (← exprC forms names l)
  | .un "!" l => return negated (← exprC forms names l)
  | .bin "&&" l r => return .both (tested (← exprC forms names l)) (tested (← exprC forms names r))
  | .bin "||" l r => return .either (tested (← exprC forms names l)) (tested (← exprC forms names r))
  | .pick _ t a b =>
    let (t, a, b) := (tested (← exprC forms names t), ← exprC forms names a, ← exprC forms names b)
    let type := if a.type == .int && b.type == .int then Ty.int else .word
    return .pick type t (castTo type a) (castTo type b)
  | .call f args =>
    let args ← (rawArguments args).mapM fun a => do return (← exprC forms names a, false)
    let (f, chain) ← callOf names (fun t a => .ok (castTo t a.1)) f args
    match f.answer with
    | some t => return .call t f.name chain
    | none => .error s!"the answer of {f.name}, which gives none"
  | _ =>
    for (op, form) in forms.bins do
      if let some held := form.against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          return joined op (← exprC forms names l) (← exprC forms names r)
    for (op, form) in forms.cmps do
      if let some held := form.against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          let (l, r) := (← exprC forms names l, ← exprC forms names r)
          let type := if l.type == .int && r.type == .int then Ty.int else .word
          return .cmp op type (castTo type l) (castTo type r)
    for (op, form) in forms.uns do
      if let some held := form.against raw [] then
        if let some l := held.lookup "left" then return minus op (← exprC forms names l)
    .error ""
where
  /-- A minus before a number of the source is a part of the number. -/
  minus (op : Un) (l : Expr) : Expr :=
    match op, l with
    | .neg, .num .int n => if 0 ≤ n then .num .int (-n) else .un .neg .int l
    | _, _ => .un op l.type l

/-- A value of Python in the type `t`, where its place can give it that type. -/
def typed (t : Ty) : Expr × Bool → Except String Expr
  | (e, loose) =>
    if e.type == t then .ok e
    else if !loose then .error s!"a value of {if t == .word then "a signed word where one with no sign" else "a word with no sign where a signed one"} belongs"
    else match e with
      | .num _ n => if inRange t n then .ok (.num t n) else .error s!"{n}, which is past the values of its type"
      | _ => if t == .word then .ok (.cast .word e) else .ok e

/-- The type of a value of Python that nothing around it gives. -/
def usual (e : Expr) : Ty := match e with
  | .num _ n => if n < 0 then .int else .word
  | _ => e.type

def usualOf (l r : Expr) : Ty := if usual l == .int || usual r == .int then .int else .word

/-- Two values of Python in one type. -/
def paired (l r : Expr × Bool) : Except String (Ty × Expr × Expr) := do
  let t := match l.2, r.2 with
    | false, _ => l.1.type
    | true, false => r.1.type
    | true, true => usualOf l.1 r.1
  return (t, ← typed t l, ← typed t r)

/-- 1 where Python shows the value as True or False. -/
def truth : Raw → Bool
  | .bin mark _ _ => ["<", "<=", ">", ">=", "==", "!=", "and", "or"].contains mark
  | .un "not" _ => true
  | _ => false

mutual

/-- A value of Python. A comparison is no value without `int`, since Python shows it as True or False. -/
partial def exprPython (forms : Forms) (names : Names) (raw : Raw) : Made := do
  match raw with
  | .name x => return (.var ((names.types.lookup x).getD .word) x, false)
  | .num n _ _ => return (.num .word n, true)
  | .un "-" (.num n _ _) =>
    if n ≤ 2147483648 then return (if n == 0 then .num .word 0 else .num .int (-n), true) else .error ""
  | .un "int" l => if truth l then return (← testPython forms names l, true)
  | .pick _ t a b =>
    let test ← testPython forms names t
    if let .ok pair := (do paired (← exprPython forms names a) (← exprPython forms names b) : Except String (Ty × Expr × Expr)) then
      return (.pick pair.1 test pair.2.1 pair.2.2, false)
  | .call f args =>
    let args ← (rawArguments args).mapM (exprPython forms names)
    let (f, chain) ← callOf names typed f args
    match f.answer with
    | some t => return (.call t f.name chain, false)
    | none => .error s!"the answer of {f.name}, which gives none"
  | _ => pure ()
  -- the low 32 places of a signed word, or of a comparison
  if let some held := forms.toWord.against raw [] then
    if let some l := held.lookup "left" then
      if let .ok (l, loose) := exprPython forms names l then
        if l.type == .int && (!loose || condition l) then return (castTo .word l, false)
  let mut question := ""
  for ((op, form), (_, formInt)) in forms.bins.zip forms.binsInt do
    let shared := form == formInt
    for (type, form) in if shared then [(none, form)] else [(some Ty.word, form), (some Ty.int, formInt)] do
      if let some held := form.against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          match exprPython forms names l, exprPython forms names r with
          | .ok l, .ok r =>
            if op.shifts then
              let t := type.getD (if l.2 then usual l.1 else l.1.type)
              let count := if r.2 then (match r.1 with | .num _ n => .num .word n | e => e) else r.1
              match typed t l with
              | .ok l =>
                if below count then return (.bin op t l count, false)
                else question := "a shift whose count is not below 32 for every input"
              | .error q => question := q
            else
              match (match type with
                | some t => do return (t, ← typed t l, ← typed t r)
                | none => paired l r : Except String (Ty × Expr × Expr)) with
              | .ok (t, l, r) => return (.bin op t l r, false)
              | .error q => question := q
          | .error q, _ | _, .error q => if question == "" then question := q
  for (t, forms_) in [(Ty.word, forms.uns), (Ty.int, forms.unsInt)] do
    for (op, form) in forms_ do
      if let some held := form.against raw [] then
        if let some l := held.lookup "left" then
          match (do typed t (← exprPython forms names l) : Except String Expr) with
          -- a minus before a number is a part of the number
          | .ok (.num .int n) => return (if op == .neg && 0 ≤ n then .num .int (-n) else .un op .int (.num .int n), false)
          | .ok l => return (.un op t l, false)
          | .error q => if question == "" then question := q
  if let some held := forms.toInt.against raw [] then
    if let some l := held.lookup "left" then
      let (l, _) ← exprPython forms names l
      return (castTo .int l, false)
  match raw with
  | .un "int" l => exprPython forms names l
  | _ => .error question

/-- A condition of Python. -/
partial def testPython (forms : Forms) (names : Names) (raw : Raw) : Except String Expr := do
  match raw with
  | .bin "and" l r => return .both (← testPython forms names l) (← testPython forms names r)
  | .bin "or" l r => return .either (← testPython forms names l) (← testPython forms names r)
  | .un "not" l => return negated (← (match l with
    | .bin .. | .un "not" _ => do
      match testPython forms names l with
      | .ok e => if truth l then return e else exprOnly l
      | .error q => .error q
    | _ => exprOnly l))
  | _ =>
    for (op, form) in forms.cmps do
      if let some held := form.against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          let (t, l, r) ← paired (← exprPython forms names l) (← exprPython forms names r)
          return .cmp op t l r
    return tested (← exprOnly raw)
where
  exprOnly (raw : Raw) : Except String Expr := do
    let (e, loose) ← exprPython forms names raw
    if loose then typed (usual e) (e, loose) else return e

end

/-- The variables of an expression. -/
def Expr.names : Expr → List String
  | .var _ x => [x]
  | .num .. | .none => []
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.names l ++ Expr.names r
  | .un _ _ l | .cast _ l | .unless l => Expr.names l
  | .pick _ t a b => Expr.names t ++ Expr.names a ++ Expr.names b
  | .call _ _ args => Expr.names args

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
   "fputs", "puts", "fprintf", "putchar", "main", "stdin", "stdout", "stderr", "uint32_t", "int32_t", "asm", "typeof",
   "unix", "linux", "range", "answer", "left", "right", "text", "None", "True", "False", "EOF", "NULL", "BUFSIZ",
   "ctypes", "math", "abs", "exit", "abort", "int64_t"]

/-- The functions of the headers that a source of C can hold, and those that gcc knows with no header. -/
def library : List String :=
  ["remove", "rename", "tmpfile", "tmpnam", "fclose", "fflush", "fopen", "freopen", "setbuf", "setvbuf", "fscanf",
   "scanf", "snprintf", "sprintf", "sscanf", "vprintf", "fgetc", "fgets", "fputc", "getc", "getchar", "gets", "putc",
   "ungetc", "fread", "fwrite", "fgetpos", "fseek", "fsetpos", "ftell", "rewind", "clearerr", "feof", "ferror",
   "perror", "getline", "malloc", "calloc", "realloc", "free", "rand", "srand", "atoi", "labs", "div", "pow", "sqrt",
   "exp", "log", "sin", "cos", "tan", "floor", "ceil", "round", "fabs", "index", "signal", "raise", "strlen",
   "memcpy", "memset", "memcmp", "strcmp", "gamma", "y0", "y1", "yn", "j0", "j1", "jn", "ffs"]

/-- The starts of the names that the headers of C define. -/
def headed : List String :=
  ["INT", "UINT", "SEEK_", "L_", "TMP_", "FILE", "FOPEN_", "PTRDIFF_", "SIZE_", "WCHAR_", "WINT_", "SIG_", "PRI", "SCN",
   "EXIT_", "RAND_", "MB_"]

/-- A name that is a variable in each language. -/
def fair (word : String) : Bool :=
  (match word.toList with | c :: rest => c.isAlpha && rest.all inName | [] => false) && !reserved.contains word &&
    !headed.any (fun start => word.startsWith start)

/-- What the reader knows at a statement. `known` holds each variable of the function with its type, and `sure` each
one with a value for every input. `seen` holds each one whose scope is open. `lifted` holds those that a block declares
first. `step` holds what a turn of a `for` ends with, and it is none outside a loop. -/
structure State where
  rest : List Placed := []
  known : List (String × Ty) := []
  sure : List String := []
  seen : List String := []
  lifted : List (String × Ty) := []
  holes : List Hole := []
  functions : List Function := []
  answer : Option Ty := none
  inside : Bool := false
  step : Option Program := none
  deriving Inhabited

abbrev Read := StateM State

def askAt (place : Nat) (symbol : String) : Read Unit := modify fun s => { s with holes := s.holes ++ [⟨place, symbol⟩] }

def wordsOf (placed : List Placed) : String := " ".intercalate ((bare placed).map Token.shown)

def placeOf (placed : List Placed) : Nat := (placed.head?.map (·.place)).getD 1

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

/-- The start of `placed` read against a form. `left` is a name, `right` is an expression, and a text that starts with
`text` is a text. -/
partial def startsAs (syntax_ : Syntax_) (form : List Token) (placed : List Placed) (gaps : Gaps) : Option (Gaps × List Placed) :=
  match form, placed with
  | [], rest => some (gaps, rest)
  | .name "right" :: more, _ => (expression syntax_ placed).bind fun (raw, after) =>
    startsAs syntax_ more after { gaps with raws := ("right", raw) :: gaps.raws }
  | .name "left" :: more, ⟨.name word, _⟩ :: after =>
    match gaps.names.lookup "left" with
    | some before => if before == word then startsAs syntax_ more after gaps else none
    | none => startsAs syntax_ more after { gaps with names := ("left", word) :: gaps.names }
  | .text "text" :: more, ⟨.text value, _⟩ :: after => startsAs syntax_ more after { gaps with text := value }
  | f :: more, p :: after => if f == p.token then startsAs syntax_ more after gaps else none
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
def mended (language : Language) (syntax_ : Syntax_) (placed : List Placed) : Option (List Placed) :=
  let place := placeOf placed
  let types := [typeWord language .word, typeWord language .int]
  language.dirty.findSome? fun d =>
    if d.form == "" || types.contains d.symbol then none
    else (startsAs syntax_ (bare (tokensOf syntax_.block d.defect)) placed {}).bind fun (gaps, after) =>
      if gaps.text.any (fun (c : Char) => d.refuses.contains c) then none
      else
        -- an expression that takes the place of a gap keeps its parentheses
        let kept : List (String × Raw) := gaps.raws.map fun held => (held.1, Raw.name ("(" ++ held.2.shown ++ ")"))
        let form := fillForm d.form { gaps with raws := kept }
        some ((tokensOf syntax_.block form).map (fun p => { p with place := place }) ++ after)

/-- 1 where each name has a value, and else a question for each one that has none. -/
def valued (place : Nat) (names : List String) : Read Bool := do
  let state ← get
  let absent := names.eraseDups.filter fun x => !state.sure.contains x
  for x in absent do askAt place s!"{x}, which has no value on each path to here"
  return absent.isEmpty

/-- `x` made a variable of the function with a value. In a block, the program gives it 0 before the block. -/
def give (nested : Bool) (x : String) (t : Ty) : Read Unit := modify fun s =>
  let old := (s.known.lookup x).isSome
  { s with
    lifted := if nested && !old then s.lifted ++ [(x, t)] else s.lifted
    known := if old then s.known else (x, t) :: s.known
    sure := if s.sure.contains x then s.sure else x :: s.sure
    seen := if s.seen.contains x then s.seen else x :: s.seen }

/-- The expression of `raw`, and 1 where its place gives its type. None where it is a question. -/
def valueOf (forms : Forms) (place : Nat) (raw : Raw) : Read (Option (Expr × Bool)) := do
  let state ← get
  let names : Names := ⟨state.known, state.functions⟩
  let made : Made := if forms.syntax_.block then exprPython forms names raw else (exprC forms names raw).map (·, false)
  match made with
  | .ok (e, loose) => if ← valued place (Expr.names e) then return some (e, loose) else return none
  | .error "" => return none
  | .error question => askAt place question; return none

/-- The expression of `raw` in the type `t`. C converts a value to the type of its place, and Python does not. -/
def valueAs (forms : Forms) (place : Nat) (t : Ty) (raw : Raw) : Read (Option Expr) := do
  match ← valueOf forms place raw with
  | none => return none
  | some (e, loose) =>
    if !forms.syntax_.block then return some (castTo t e)
    match typed t (e, loose) with
    | .ok e => return some e
    | .error question => askAt place question; return none

/-- The expression of `raw` where nothing around it gives its type. -/
def valueAlone (forms : Forms) (place : Nat) (raw : Raw) : Read (Option Expr) := do
  match ← valueOf forms place raw with
  | none => return none
  | some (e, loose) => if loose then return (typed (usual e) (e, loose)).toOption else return some e

/-- The test of a branch or of a loop. -/
def testOf (forms : Forms) (place : Nat) (raw : Raw) : Read (Option Expr) := do
  if !forms.syntax_.block then return (← valueOf forms place raw).map (fun e => tested e.1)
  let state ← get
  match testPython forms ⟨state.known, state.functions⟩ raw with
  | .ok e => if ← valued place (Expr.names e) then return some e else return none
  | .error "" => return none
  | .error question => askAt place question; return none

/-- The program that gives `x` the value `e`. -/
def assigned (nested : Bool) (place : Nat) (x : String) (t : Ty) (e : Expr) : Read (Option Program) := do
  if !fair x then
    askAt place s!"{x}, which is no name of a variable in each language"
    return none
  give nested x t
  return some (.set t x e .done)

/-- A statement with no block in it that both languages have, where the tables hold its form. -/
def shared (language : Language) (forms : Forms) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let block := forms.syntax_.block
  let starts := fun form => startsAs forms.syntax_ (bare (tokensOf block form)) placed {}
  -- a text to the output
  if let some (gaps, after) := starts (rowOf language "out").probe then
    if questions gaps.text.toList then
      askAt place "a text with ??, which C can read as one character"
      return none
    return some (.text gaps.text .done, after)
  if block then
    if let some (gaps, after) := starts language.layout.showWord then
      return (← valueAlone forms place ((gaps.raws.lookup "right").getD default)).map (.out · .done, after)
  else
    for (t, form) in [(Ty.word, language.layout.showWord), (Ty.int, language.layout.showInt)] do
      if let some (gaps, after) := starts form then
        return (← valueAs forms place t ((gaps.raws.lookup "right").getD default)).map (.out · .done, after)
  for (op, form) in forms.updates do
    if let some (gaps, after) := starts form then
      if let (some x, some raw) := (gaps.names.lookup "left", gaps.raws.lookup "right") then
        let state ← get
        if !(← valued place [x]) then return none
        let type := (state.known.lookup x).getD .word
        if !block then
          let some (e, _) ← valueOf forms place raw | return none
          if type == .word then
            return some (.update op x (if op.shifts then counted e else castTo .word e) .done, after)
          return some (.set .int x (castTo .int (joined op (.var .int x) e)) .done, after)
        -- the operators of Python with one form for both types have it for a signed word too
        let same := forms.bins.lookup op == forms.binsInt.lookup op
        if type == .int && !same then
          askAt place s!"{x}, a signed word under an operator on words with no sign"
          return none
        let e ← if op.shifts then valueAlone forms place raw else valueAs forms place type raw
        let some e := e | return none
        let e := if op.shifts then (match e with | .num _ n => .num .word n | e => e) else e
        if op.shifts && !below e then
          askAt place "a shift whose count is not below 32 for every input"
          return none
        if type == .word then return some (.update op x e .done, after)
        return some (.set .int x (.bin op .int (.var .int x) e) .done, after)
  return none

/-- The statements that end a function, a loop or a turn, and a call whose answer nothing reads. `ends` takes the end
of the statement off. -/
def jumps (forms : Forms) (placed : List Placed) (ends : List Placed → Option (List Placed)) :
    Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let state ← get
  match placed with
  | ⟨.name "break", _⟩ :: rest =>
    if state.step.isNone then return none
    return (ends rest).map (.stop .done, ·)
  | ⟨.name "continue", _⟩ :: rest =>
    match state.step with
    | none => return none
    | some step => return (ends rest).map (step.append (.next .done), ·)
  | ⟨.name "return", _⟩ :: rest =>
    if !state.inside then return none
    match state.answer, ends rest with
    | none, some after => return some (.leave .done, after)
    | none, none => return none
    | some _, some _ => return none
    | some t, none =>
      match expression forms.syntax_ rest with
      | some (raw, rest) =>
        match ends rest with
        | none => return none
        | some after => return (← valueAs forms place t raw).map (.ret · .done, after)
      | none => return none
  | ⟨.name f, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    match arguments forms.syntax_ rest, called state.functions f with
    | some (args, rest), some function =>
      match ends rest with
      | none => return none
      | some after =>
        let names : Names := ⟨state.known, state.functions⟩
        let block := forms.syntax_.block
        let made : Except String (Function × Expr) := do
          let args ← (rawArguments args).mapM fun a =>
            if block then exprPython forms names a else (exprC forms names a).map (·, false)
          callOf names (if block then typed else fun t a => .ok (castTo t a.1)) f args
        match made with
        | .ok (_, chain) =>
          if ← valued place (Expr.names chain) then return some (.act function.name chain .done, after) else return none
        | .error question => if question != "" then askAt place question
                             return none
    | _, _ => return none
  | _ => return none

/-- 1 where no path reaches the end of the program. -/
def Program.ends : Program → Bool
  | .ret .. | .leave _ | .stop _ | .next _ => true
  | .done => false
  | .branch _ yes no rest => (Program.ends yes && Program.ends no) || Program.ends rest
  | .loop (.cmp .ne _ (.num _ n) (.num _ 0)) body rest => (n != 0 && !stops body) || Program.ends rest
  | .loop _ _ rest => Program.ends rest
  | .set _ _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest => Program.ends rest
where
  /-- 1 where the program can end the loop that holds it. -/
  stops : Program → Bool
    | .stop _ => true
    | .branch _ yes no rest => stops yes || stops no || stops rest
    | .done | .ret .. | .leave _ | .next _ => false
    | .loop _ _ rest | .set _ _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest => stops rest

/-- The program of a part with the variables that its blocks declare first, each given 0 before it. -/
def raised (nested : Bool) (part : Program) : Read Program := do
  let state ← get
  if nested || state.lifted.isEmpty then return part
  set { state with lifted := [] }
  return state.lifted.foldr (fun (x, t) rest => .set t x (.num t 0) rest) part

/-- A block read in a scope of its own. Its variables keep their place in the program. -/
def inScope {α : Type} (body : Read α) : Read α := do
  let before ← get
  let made ← body
  modify fun s => { s with seen := before.seen }
  return made

/-- The two blocks of a branch. A variable has a value after it where each block that reaches the end gives one. -/
def branched (yes no : Read Program) : Read (Program × Program) := do
  let sure := (← get).sure
  let yes ← inScope yes
  let sureYes := (← get).sure
  modify ({ · with sure := sure })
  let no ← inScope no
  let sureNo := (← get).sure
  let after := if Program.ends yes then sureNo else if Program.ends no then sureYes else sureNo.filter sureYes.contains
  modify ({ · with sure := after })
  return (yes, no)

/-- The body of a loop whose turns end with `step`. A variable that only the body gives a value has none after it. -/
def looped (step : Program) (body : Read Program) : Read Program := do
  let before ← get
  modify ({ · with step := some step })
  let made ← inScope body
  modify ({ · with sure := before.sure, step := before.step })
  return made

/-! ### The statements of C -/

/-- The statement that `placed` starts with, as a question. -/
def asked (forms : Forms) (placed : List Placed) (mark : Nat) : Read Program := do
  let (first, after) := statementOf 0 placed
  -- a statement that asked for a part of itself asks no more
  if (← get).holes.length == mark then askAt (placeOf placed) (wordsOf (first.take 24))
  modify fun s => { s with rest := if first.isEmpty then placed.drop 1 else after }
  -- the names that the statement declares cause no question of their own
  for (at_, p) in (List.range first.length).zip first do
    if let some (t, ⟨.name x, _⟩ :: _) := typeAt forms.syntax_.types (first.drop at_) then
      let _ := p
      modify fun s => { s with sure := x :: s.sure, seen := x :: s.seen, known := s.known ++ [(x, t)] }
  return .done

/-- The words before a type of C that change nothing here. -/
def plainWords (inside : Bool) : List Placed → List Placed
  | ⟨.name word, at_⟩ :: rest =>
    if (if inside then ["const", "register"] else ["static", "extern", "inline", "const"]).contains word
    then plainWords inside rest else ⟨.name word, at_⟩ :: rest
  | rest => rest

/-- The declarators after a type, up to the semicolon. -/
partial def declared (forms : Forms) (nested : Bool) (t : Ty) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let state ← get
  let ending := fun (first : Program) (rest : List Placed) => do
    match rest with
    | ⟨.mark ";", _⟩ :: after => return some (first, after)
    | ⟨.mark ",", _⟩ :: more => return (← declared forms nested t more).map fun (p, after) => (first.append p, after)
    | _ => return none
  match placed with
  | ⟨.name x, _⟩ :: rest =>
    if state.seen.contains x then
      askAt place s!"a second {x} where the first is in scope"
      return none
    if ((state.known.lookup x).getD t) != t then
      askAt place s!"a second {x} of another type"
      return none
    match rest with
    | ⟨.mark "=", _⟩ :: value =>
      let some (raw, rest) := expression forms.syntax_ value | return none
      let some e ← valueAs forms place t raw | return none
      let some first ← assigned nested place x t e | return none
      ending first rest
    | _ =>
      if !(rest.head?.map (·.token) == some (.mark ";") || rest.head?.map (·.token) == some (.mark ",")) then return none
      let some first ← assigned nested place x t (.num t 0) | return none
      modify fun s => { s with sure := s.sure.filter (· != x) }
      ending first rest
  | _ => return none

/-- A statement of C with no block in it. -/
def simpleC (language : Language) (forms : Forms) (nested : Bool) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let mark := (← get).holes.length
  if let some made ← shared language forms placed then return some made
  if (← get).holes.length != mark then return none
  if let some (t, rest) := typeAt forms.syntax_.types (plainWords true placed) then return ← declared forms nested t rest
  if let ⟨.name x, _⟩ :: ⟨.mark "=", _⟩ :: value := placed then
    let state ← get
    if let some (raw, ⟨.mark ";", _⟩ :: after) := expression forms.syntax_ value then
      if !state.seen.contains x then
        askAt place s!"{x}, which no declaration in scope gives"
        return none
      let t := (state.known.lookup x).getD .word
      let some e ← valueAs forms place t raw | return none
      return (← assigned nested place x t e).map (·, after)
    return none
  jumps forms placed fun rest => match rest with
    | ⟨.mark ";", _⟩ :: after => some after
    | _ => none

/-- The tokens of the last part of a `for`, up to its parenthesis, and those after it. -/
def stepOf (depth : Nat) : List Placed → List Placed × List Placed
  | [] => ([], [])
  | p :: rest =>
    if p.token == .mark ")" && depth == 0 then ([], rest)
    else
      let next := if p.token == .mark "(" then depth + 1 else if p.token == .mark ")" then depth - 1 else depth
      let (first, after) := stepOf next rest
      (p :: first, after)

mutual

partial def statementC (language : Language) (forms : Forms) (nested : Bool) (depth : Nat) : Read Program := do
  let placed := (← get).rest
  let place := placeOf placed
  let mark := (← get).holes.length
  match placed with
  | ⟨.mark ";", _⟩ :: after => modify ({ · with rest := after }); return .done
  | ⟨.mark "{", _⟩ :: after =>
    modify ({ · with rest := after })
    raised nested (← inScope (blockC language forms true))
  | ⟨.name "if", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    if let some (raw, ⟨.mark ")", _⟩ :: body) := expression forms.syntax_ after then
      if let some t ← testOf forms place raw then
        modify ({ · with rest := body })
        let (yes, no) ← branched (statementC language forms true 0) do
          match (← get).rest with
          | ⟨.name "else", _⟩ :: rest =>
            modify ({ · with rest := rest })
            statementC language forms true 0
          | _ => return .done
        return ← raised nested (.branch t yes no .done)
    asked forms placed mark
  | ⟨.name "while", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    if let some (raw, ⟨.mark ")", _⟩ :: body) := expression forms.syntax_ after then
      if let some t ← testOf forms place raw then
        modify ({ · with rest := body })
        let made ← looped .done (statementC language forms true 0)
        return ← raised nested (.loop t made .done)
    asked forms placed mark
  | ⟨.name "for", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    -- the first part, the test, and the last part, which ends each turn
    let made ← inScope (α := Option Program) do
      modify ({ · with rest := after })
      let first ← statementC language forms true 0
      let rest := (← get).rest
      let test : Option (Expr × List Placed) ← match rest with
        | ⟨.mark ";", _⟩ :: rest => pure (some (tested (.num .word 1), rest))
        | _ => match expression forms.syntax_ rest with
          | some (raw, ⟨.mark ";", _⟩ :: rest) => pure ((← testOf forms place raw).map (·, rest))
          | _ => pure none
      let some (t, rest) := test | return none
      let (step, body) := stepOf 0 rest
      let step ← if step.isEmpty then pure Program.done else do
        modify ({ · with rest := step ++ [⟨.mark ";", place⟩] })
        let made ← statementC language forms true 0
        if !(← get).rest.isEmpty then askAt place (wordsOf step)
        pure made
      modify ({ · with rest := body })
      let inner ← looped step (statementC language forms true 0)
      return some (first.append (.loop t (if Program.ends inner then inner else inner.append step) .done))
    match made with
    | some program => raised nested program
    | none => asked forms placed mark
  | _ =>
    match ← simpleC language forms nested placed with
    | some (program, after) =>
      modify ({ · with rest := after })
      return program
    | none =>
      if (← get).holes.length == mark && depth < 6 then
        if let some again := mended language forms.syntax_ placed then
          modify ({ · with rest := again })
          return ← statementC language forms nested (depth + 1)
      asked forms placed mark

/-- The statements up to the brace that closes the block. -/
partial def blockC (language : Language) (forms : Forms) (nested : Bool) : Read Program := do
  let state ← get
  match state.rest with
  | [] =>
    askAt 1 "a block that does not close"
    return .done
  | ⟨.mark "}", _⟩ :: after => modify ({ · with rest := after }); return .done
  | ⟨.name "return", _⟩ :: ⟨.num "0", _⟩ :: ⟨.mark ";", _⟩ :: ⟨.mark "}", place⟩ :: after =>
    -- the last statement of the main program
    if !nested && !state.inside then
      modify ({ · with rest := ⟨.mark "}", place⟩ :: after })
      return ← blockC language forms nested
    statements_
  | _ => statements_
where
  statements_ : Read Program := do
    let first ← statementC language forms nested 0
    return first.append (← blockC language forms nested)

end

/-- The parameters of a function of C up to the parenthesis that closes them. A declaration can leave out a name. -/
partial def parametersC (forms : Forms) (placed : List Placed) : Option (List (String × Ty) × List Placed) :=
  match placed with
  | ⟨.mark ")", _⟩ :: after => some ([], after)
  | ⟨.name "void", _⟩ :: ⟨.mark ")", _⟩ :: after => some ([], after)
  | _ => (typeAt forms.syntax_.types (plainWords true placed)).bind fun (t, rest) =>
    let (x, rest) := match rest with
      | ⟨.name x, _⟩ :: rest => (x, rest)
      | _ => ("", rest)
    match rest with
    | ⟨.mark ")", _⟩ :: after => some ([(x, t)], after)
    | ⟨.mark ",", _⟩ :: more => (parametersC forms more).map fun (others, after) => ((x, t) :: others, after)
    | _ => none

/-- The body of a function, read with its parameters alone in scope. -/
def bodied (place : Nat) (f : Function) (body : Read Program) : Read Function := do
  let before ← get
  for (x, _) in f.parameters do
    if !fair x then askAt place s!"{x}, which is no name of a variable in each language"
  let names := f.parameters.map (·.1)
  if names.eraseDups.length != names.length then askAt place s!"two parameters of {f.name} with one name"
  modify fun s => { s with known := f.parameters, sure := names, seen := names, lifted := [], answer := f.answer, inside := true, step := none }
  let mark := (← get).holes.length
  let body ← body
  if f.answer.isSome && !Program.ends body && (← get).holes.length == mark then
    askAt place s!"a path of {f.name} that gives no answer"
  modify fun s => { s with known := before.known, sure := before.sure, seen := before.seen, lifted := [], answer := none, inside := false, step := none }
  return { f with body := body }

/-- `f` among the functions that a call can reach. -/
def entered (f : Function) : Read Unit := modify fun s =>
  { s with functions := s.functions.filter (·.name != f.name) ++ [f] }

/-- The lines that a source of C can start with. -/
def includes (language : Language) : List Token :=
  bare (tokensOf false "#include <stdio.h>\n#include <stdint.h>\n") ++
    (language.dirty.filter (·.defect.startsWith "#")).flatMap (fun d => bare (tokensOf false d.defect))

/-- The parts of a source of C: its functions, and its main program. -/
partial def partsC (language : Language) (forms : Forms) (functions : List Function) (main : Option Program) :
    Read (List Function × Option Program) := do
  let placed := (← get).rest
  let place := placeOf placed
  let heads := (language.layout.head :: (language.dirty.filter (·.symbol == (rowOf language "program").side.word)).map (·.defect)).map
    fun head => bare (tokensOf false head) ++ [.mark "{"]
  match placed with
  | [] => return (functions, main)
  | _ =>
    if let some head := heads.find? (fun head => bare (placed.take head.length) == head) then
      modify ({ · with rest := placed.drop head.length, known := [], sure := [], seen := [], lifted := [] })
      let program ← blockC language forms false
      if main.isSome then askAt place "a second main"
      return ← partsC language forms functions (some program)
    let start := plainWords false placed
    let answer : Option (Option Ty × List Placed) := match start with
      | ⟨.name "void", _⟩ :: rest => some (none, rest)
      | _ => (typeAt forms.syntax_.types start).map fun (t, rest) => (some t, rest)
    if let some (answer, ⟨.name name, _⟩ :: ⟨.mark "(", _⟩ :: rest) := answer then
      if let some (parameters, after) := parametersC forms rest then
        let f : Function := ⟨name, parameters, answer, .done⟩
        match after with
        | ⟨.mark ";", _⟩ :: after =>
          if name != "main" then
            if !(← get).functions.any (·.name == name) then entered f
            modify ({ · with rest := after })
            return ← partsC language forms functions main
        | ⟨.mark "{", _⟩ :: body =>
          if name != "main" then
            if !fair name || library.contains name then askAt place s!"{name}, which is no name of a function in each language"
            if functions.any (·.name == name) then askAt place s!"a second function {name}"
            entered f
            modify ({ · with rest := body })
            let whole ← bodied place f (blockC language forms false)
            entered whole
            return ← partsC language forms (functions ++ [whole]) main
        | _ => pure ()
    let _ ← asked forms placed (← get).holes.length
    partsC language forms functions main

def sourceC (language : Language) (forms : Forms) : Read Source := do
  let placed := (← get).rest
  let isLine := fun (p : Placed) => match p.token with | .line _ => true | _ => false
  for p in placed.filter isLine do
    if !(includes language).contains p.token then askAt p.place (Token.shown p.token)
  modify ({ · with rest := placed.filter (fun p => !isLine p) })
  let (functions, main) ← partsC language forms [] none
  if main.isNone && (← get).holes.isEmpty then askAt 1 "a source with no main"
  return ⟨functions, main.getD .done⟩

/-! ### The statements of Python -/

/-- A line of Python: its margin and its tokens. -/
structure Line where
  margin : Nat
  words : List Placed
  deriving Inhabited

def linesOf (source : String) : List Line :=
  (((source.replace "\r" "").splitOn "\n").zipIdx 1).filterMap fun (line, place) =>
    let words := (tokensOf true line).map fun p => { p with place := place }
    let margin := line.toList.takeWhile (fun c => c == ' ' || c == '\t')
    if words.isEmpty then none
    else some ⟨margin.length, if margin.contains '\t' then ⟨.mark "a tab in the margin of", place⟩ :: words else words⟩

/-- The lines of the block that is deeper than `margin`, and those after it. -/
def deeper (margin : Nat) (lines : List Line) : List Line × List Line := lines.span (margin < ·.margin)

/-- A line of Python with no block under it. -/
def simplePython (language : Language) (forms : Forms) (nested : Bool) (placed : List Placed) :
    Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let mark := (← get).holes.length
  if let some made ← shared language forms placed then return some made
  if (← get).holes.length != mark then return none
  let state ← get
  let value := fun (x : String) (note : Option Ty) (words : List Placed) => do
    let some (raw, after) := expression forms.syntax_ words | return none
    match note, state.known.lookup x with
    | some t, some old =>
      if t != old then
        askAt place s!"a second {x} of another type"
        return none
    | _, _ => pure ()
    match note.orElse (fun _ => state.known.lookup x) with
    | some t =>
      let some e ← valueAs forms place t raw | return none
      return (← assigned nested place x t e).map (·, after)
    | none =>
      let some e ← valueAlone forms place raw | return none
      return (← assigned nested place x e.type e).map (·, after)
  match placed with
  | ⟨.name x, _⟩ :: ⟨.mark "=", _⟩ :: words => value x none words
  | ⟨.name x, _⟩ :: ⟨.mark ":", _⟩ :: rest =>
    match typeAt forms.syntax_.types rest with
    | some (t, ⟨.mark "=", _⟩ :: words) => value x (some t) words
    | _ => return none
  | _ => jumps forms placed fun rest => if rest.isEmpty then some [] else none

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
        if line.margin != first.margin then
          askAt (placeOf line.words) ("a margin of its own before " ++ wordsOf (line.words.take 24))
          return ← go rest
        let (program, after) ← statementPython language forms nested 0 line rest
        return program.append (← go after)
    go lines

partial def statementPython (language : Language) (forms : Forms) (nested : Bool) (depth : Nat) (line : Line) (rest : List Line) :
    Read (Program × List Line) := do
  let place := placeOf line.words
  let mark := (← get).holes.length
  let (body, after) := deeper line.margin rest
  let question : Read (Program × List Line) := do
    if (← get).holes.length == mark then askAt place (wordsOf (line.words.take 24))
    return (.done, after)
  let testAnd := fun (words : List Placed) => do
    match expression forms.syntax_ words with
    | some (raw, [⟨.mark ":", _⟩]) => if body.isEmpty then pure none else testOf forms place raw
    | _ => pure none
  match line.words with
  | [⟨.name "pass", _⟩] => if body.isEmpty then return (.done, after) else question
  | ⟨.name "if", _⟩ :: words =>
    match ← testAnd words with
    | none => question
    | some t =>
      let (no, last) : Read Program × List Line := match after with
        | ⟨margin, [⟨.name "else", _⟩, ⟨.mark ":", at_⟩]⟩ :: more =>
          if margin != line.margin then (pure .done, after)
          else
            let (other, last) := deeper line.margin more
            (do
              if other.isEmpty then askAt at_ "else :"
              blockPython language forms true other, last)
        | ⟨margin, ⟨.name "elif", at_⟩ :: words⟩ :: more =>
          if margin != line.margin then (pure .done, after)
          else
            -- an elif is an if in the block of an else
            let whole := chain line.margin more
            (do
              let (made, _) ← statementPython language forms true 0 ⟨margin, ⟨.name "if", at_⟩ :: words⟩ whole.1
              return made, whole.2)
        | _ => (pure .done, after)
      let (yes, no) ← branched (blockPython language forms true body) no
      return (← raised nested (.branch t yes no .done), last)
  | ⟨.name "while", _⟩ :: words =>
    match ← testAnd words with
    | none => question
    | some t =>
      let made ← looped .done (blockPython language forms true body)
      return (← raised nested (.loop t made .done), after)
  | _ =>
    if !body.isEmpty then return ← question
    match ← simplePython language forms nested line.words with
    | some (program, []) => return (← raised nested program, after)
    | some (_, _) => question
    | none =>
      if (← get).holes.length == mark && depth < 6 then
        if let some again := mended language forms.syntax_ line.words then
          return ← statementPython language forms nested (depth + 1) { line with words := again } rest
      question
where
  /-- The lines of an `elif` with each `elif` and `else` after it, and the lines after those. -/
  chain (margin : Nat) (lines : List Line) : List Line × List Line :=
    let (body, after) := deeper margin lines
    match after with
    | ⟨m, ⟨.name word, at_⟩ :: words⟩ :: more =>
      if m == margin && (word == "elif" || word == "else") then
        let (others, last) := chain margin more
        (body ++ [⟨m, ⟨.name word, at_⟩ :: words⟩] ++ others, last)
      else (body, after)
    | _ => (body, after)

end

/-- The head of a function of Python: its name, its parameters and its answer, where its body gives one. -/
def headPython (forms : Forms) (line : Line) (body : List Line) : Option Function :=
  let answers := body.any fun l => match l.words with
    | ⟨.name "return", _⟩ :: _ :: _ => true
    | _ => false
  let rec parameters : Nat → List Placed → Option (List (String × Ty) × List Placed)
    | 0, _ => none
    | n + 1, placed => match placed with
      | ⟨.mark ")", _⟩ :: after => some ([], after)
      | ⟨.name x, _⟩ :: rest =>
        let (t, rest) := match rest with
          | ⟨.mark ":", _⟩ :: note => (typeAt forms.syntax_.types note).getD (.word, rest)
          | _ => (.word, rest)
        match rest with
        | ⟨.mark ")", _⟩ :: after => some ([(x, t)], after)
        | ⟨.mark ",", _⟩ :: more => (parameters n more).map fun (others, after) => ((x, t) :: others, after)
        | _ => none
      | _ => none
  match line.words with
  | ⟨.name "def", _⟩ :: ⟨.name name, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    match parameters rest.length rest with
    | some (parameters, [⟨.mark ":", _⟩]) => some ⟨name, parameters, if answers then some .word else none, .done⟩
    | some (parameters, ⟨.mark "->", _⟩ :: note) =>
      match typeAt forms.syntax_.types note with
      | some (t, [⟨.mark ":", _⟩]) => some ⟨name, parameters, some t, .done⟩
      | _ => none
    | _ => none
  | _ => none

def sourcePython (language : Language) (forms : Forms) (text : String) : Read Source := do
  let lines := linesOf text
  let lines := lines.dropWhile fun line => match line.words with
    | [⟨.name "import", _⟩, ⟨.name module, _⟩] => module == "ctypes" || module == "math"
    | _ => false
  if let some first := lines.head? then
    if first.margin != 0 then askAt 1 "a margin before the first line"
  -- the heads come first, since a function can call one after it
  let rec parts : Nat → List Line → List (Line × List Line) × List Line
    | 0, lines => ([], lines)
    | n + 1, lines => match lines with
      | ⟨0, ⟨.name "def", at_⟩ :: words⟩ :: rest =>
        let (body, after) := deeper 0 rest
        let (others, last) := parts n after
        ((⟨0, ⟨.name "def", at_⟩ :: words⟩, body) :: others, last)
      | lines => ([], lines)
  let (functions, main) := parts lines.length lines
  let mut heads := []
  for (line, body) in functions do
    match headPython forms line body with
    | none => askAt (placeOf line.words) (wordsOf (line.words.take 24))
    | some f =>
      if !fair f.name || library.contains f.name then
        askAt (placeOf line.words) s!"{f.name}, which is no name of a function in each language"
      if (← get).functions.any (·.name == f.name) then askAt (placeOf line.words) s!"a second function {f.name}"
      entered f
      heads := heads ++ [(f, line, body)]
  let mut made := []
  for (f, line, body) in heads do
    if body.isEmpty then askAt (placeOf line.words) (wordsOf line.words)
    let whole ← bodied (placeOf line.words) f (blockPython language forms false body)
    entered whole
    made := made ++ [whole]
  modify ({ · with known := [], sure := [], seen := [], lifted := [] })
  let main ← blockPython language forms false main
  return ⟨made, main⟩

/-! ### What both languages ask of a whole source -/

def Expr.calls : Expr → List String
  | .call _ f args => f :: Expr.calls args
  | .var .. | .num .. | .none => []
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.calls l ++ Expr.calls r
  | .un _ _ l | .cast _ l | .unless l => Expr.calls l
  | .pick _ t a b => Expr.calls t ++ Expr.calls a ++ Expr.calls b

/-- The calls of each expression of a program, one list for each expression. -/
def Program.calls : Program → List (List String)
  | .done => []
  | .set _ _ e rest | .update _ _ e rest | .out e rest | .ret e rest => Expr.calls e :: Program.calls rest
  | .act f args rest => (f :: Expr.calls args) :: Program.calls rest
  | .branch t yes no rest => Expr.calls t :: (Program.calls yes ++ Program.calls no ++ Program.calls rest)
  | .loop t body rest => Expr.calls t :: (Program.calls body ++ Program.calls rest)
  | .text _ rest | .leave rest | .stop rest | .next rest => Program.calls rest

def Program.writes : Program → Bool
  | .out .. | .text .. => true
  | .done => false
  | .branch _ yes no rest => Program.writes yes || Program.writes no || Program.writes rest
  | .loop _ body rest => Program.writes body || Program.writes rest
  | .set _ _ _ rest | .update _ _ _ rest | .act _ _ rest | .ret _ rest | .leave rest | .stop rest | .next rest =>
    Program.writes rest

/-- The functions that write an output, or that call one that does. -/
def writers (source : Source) : List String :=
  let direct := (source.functions.filter (fun f => Program.writes f.body)).map (·.name)
  (List.range source.functions.length).foldl (fun found _ =>
    (source.functions.filter fun f => found.contains f.name || (Program.calls f.body).any (·.any found.contains)).map (·.name)) direct

/-- The questions of a whole source. C does not give the order of two calls in one expression, and Python does. The
two outputs thus differ where one of the calls writes. A name also belongs to one thing alone. -/
def whole (source : Source) : List String :=
  let writers := writers source
  let programs := source.main :: source.functions.map (·.body)
  let names := source.functions.map (·.name)
  let mixed := (programs.flatMap Program.calls).filter fun calls => 1 < calls.length && calls.any writers.contains
  let variables := source.main.sets.map (·.1) ++ source.functions.flatMap (fun f => f.parameters.map (·.1) ++ f.body.sets.map (·.1))
  let absent := (programs.flatMap Program.calls).flatten.eraseDups.filter fun f => !names.contains f
  (absent.map fun f => s!"the function {f}, which the source declares and does not hold") ++ (mixed.map fun calls => s!"two calls in one expression where one writes an output: {", ".intercalate calls}") ++
    (variables.eraseDups.filter names.contains).map fun x => s!"{x}, which is a variable and a function"

/-- The program of a source, or each question that the source has. -/
def read (language : Language) (text : String) : Except (List String) Source :=
  let forms := formsOf language
  let act : Read Source :=
    if language.layout.block then sourcePython language forms text
    else do
      modify ({ · with rest := tokensOf false text })
      sourceC language forms
  let (source, state) := act.run {}
  match state.holes with
  | [] => .ok source
  | holes => .error (holes.map fun h => s!"line {h.place}: {language.name} has no symbol for {h.symbol}")

/-- 1 where the text reads as the source. -/
def reads (language : Language) (text : String) (source : Source) : Bool :=
  match read language text with
  | .ok other => decide (other = source)
  | .error _ => false

/-! ## The write -/

def numberC (t : Ty) (n : Int) : Raw :=
  match t with
  | .word => .num n.toNat true (toString n.toNat ++ "u")
  | .int =>
    if n == -2147483648 then .un "(int32_t)" (.num 2147483648 true "2147483648u")
    else if n < 0 then .un "-" (.num (-n).toNat false (toString (-n).toNat)) else .num n.toNat false (toString n.toNat)

def gapsOf (left right : Raw) (gap : String) : Raw := if gap == "left" then left else right

/-- An expression in the canonical forms of C. -/
def rawC (forms : Forms) : Expr → Raw
  | .var _ x => .name x
  | .num t n => numberC t n
  | .bin op t left right =>
    let gaps := gapsOf (rawC forms left) (rawC forms right)
    -- a constant that is not -1 needs no test of the divisor
    let plain := match right with | .num _ n => n != 0 && n != -1 | _ => false
    match t with
    | .word => ((forms.bins.lookup op).getD default).fill gaps
    | .int =>
      if (op == .div || op == .rem) && plain then ((forms.bins.lookup op).getD default).fill gaps
      else ((forms.binsInt.lookup op).getD default).fill gaps
  | .un op t left => (((if t == .word then forms.uns else forms.unsInt).lookup op).getD default).fill fun _ => rawC forms left
  | .cast t left => (if t == .word then forms.toWord else forms.toInt).fill fun _ => rawC forms left
  | .cmp op _ left right => ((forms.cmps.lookup op).getD default).fill (gapsOf (rawC forms left) (rawC forms right))
  | .unless left => forms.zero.fill fun _ => rawC forms left
  | .both left right => .bin "&&" (rawC forms left) (rawC forms right)
  | .either left right => .bin "||" (rawC forms left) (rawC forms right)
  | .pick _ test yes no => .pick false (rawC forms test) (rawC forms yes) (rawC forms no)
  | .call _ f args => .call f (rawC forms args)
  | .arg first rest => .arg (rawC forms first) (rawC forms rest)
  | .none => .none

/-- 1 where the text of a value in Python does not show its type. -/
def looseIn : Expr → Bool
  | .num .. => true
  | .cast .word e => condition e
  | e => condition e

/-- The type that the reader gives a value of Python with nothing around it. -/
def usualIn : Expr → Ty
  | .num _ n => if n < 0 then .int else .word
  | .cast .word e => if condition e then .int else .word
  | e => e.type

mutual

/-- An expression in the canonical forms of Python. The place of a loose value gives its type. -/
partial def rawPython (forms : Forms) : Expr → Raw
  | .var _ x => .name x
  | .num _ n => if n < 0 then .un "-" (.num (-n).toNat true (toString (-n).toNat)) else .num n.toNat true (toString n.toNat)
  | .bin op t left right =>
    let form := fun forms_ => ((List.lookup op forms_).getD default : Raw)
    let same := form forms.bins == form forms.binsInt
    let (l, r) := if op.shifts then ((if same then alone forms left else rawPython forms left), rawPython forms right)
      else if same then pair forms t left right else (rawPython forms left, rawPython forms right)
    (form (if t == .word then forms.bins else forms.binsInt)).fill (gapsOf l r)
  | .un op t left => (((if t == .word then forms.uns else forms.unsInt).lookup op).getD default).fill fun _ => rawPython forms left
  | .cast .word left => if condition left then .un "int" (testRaw forms left) else forms.toWord.fill fun _ => rawPython forms left
  | .cast .int left => forms.toInt.fill fun _ => rawPython forms left
  | .pick t test yes no =>
    let (a, b) := pair forms t yes no
    .pick true (testRaw forms test) a b
  | .call _ f args => .call f (rawPython forms args)
  | .arg first rest => .arg (rawPython forms first) (rawPython forms rest)
  | .none => .none
  | e => .un "int" (testRaw forms e)

/-- A value whose place gives it no type. -/
partial def alone (forms : Forms) (e : Expr) : Raw :=
  if looseIn e && usualIn e != e.type then anchored forms e else rawPython forms e

/-- A loose value with its type. -/
partial def anchored (forms : Forms) (e : Expr) : Raw :=
  (if e.type == .word then forms.toWord else forms.toInt).fill fun _ => rawPython forms e

/-- Two values of one type. Where both are loose, one of them takes its type with it. -/
partial def pair (forms : Forms) (t : Ty) (l r : Expr) : Raw × Raw :=
  let usual := if usualIn l == .int || usualIn r == .int then Ty.int else .word
  if looseIn l && looseIn r && usual != t then
    let first := t == .int || (match l with | .num .. => false | _ => true)
    if first then (anchored forms l, rawPython forms r) else (rawPython forms l, anchored forms r)
  else (rawPython forms l, rawPython forms r)

/-- A condition in the canonical forms of Python. -/
partial def testRaw (forms : Forms) : Expr → Raw
  | .cmp op t left right =>
    let (l, r) := pair forms t left right
    ((forms.cmps.lookup op).getD default).fill (gapsOf l r)
  | .unless left => .un "not" (if condition left then testRaw forms left else alone forms left)
  | .both left right => .bin "and" (testRaw forms left) (testRaw forms right)
  | .either left right => .bin "or" (testRaw forms left) (testRaw forms right)
  | e => alone forms e

end

/-- What the writer needs of a language. -/
structure Writer where
  language : Language
  forms : Forms

def Writer.block (w : Writer) : Bool := w.language.layout.block
def Writer.value (w : Writer) (e : Expr) : Raw := if w.block then rawPython w.forms e else rawC w.forms e
def Writer.single (w : Writer) (e : Expr) : Raw := if w.block then alone w.forms e else rawC w.forms e
def Writer.test (w : Writer) (e : Expr) : String := (if w.block then testRaw w.forms e else rawC w.forms e).shown
def Writer.stop (w : Writer) : String := if w.block then "" else ";"

/-- The statement that gives `x` its first value. -/
def Writer.declares (w : Writer) (t : Ty) (x value : String) : String :=
  if !w.block then typeWord w.language t ++ " " ++ x ++ " = " ++ value ++ ";"
  else if t == .int then x ++ ": " ++ typeWord w.language t ++ " = " ++ value else x ++ " = " ++ value

/-- The lines of a program after the margin `margin`. `known` holds the variables that the function declared before it.
The answer holds them after it too. -/
def linesFrom (w : Writer) (margin : String) : Program → List String → List String × List String
  | .done, known => ([], known)
  | .set t x e rest, known =>
    let fresh := !known.contains x
    -- a first value of Python with no note gives its own type
    let value := (if w.block && fresh && t == .word then w.single e else w.value e).shown
    let line := if fresh then w.declares t x value else x ++ " = " ++ value ++ w.stop
    one line rest (x :: known)
  | .update op x e rest, known =>
    let value := if op.shifts then w.single e else w.value e
    one (fillForm ((w.forms.updates.lookup op).getD "") { names := [("left", x)], raws := [("right", value)] }) rest known
  | .out e rest, known =>
    let form := if e.type == .word then w.language.layout.showWord else w.language.layout.showInt
    one (fillForm form { raws := [("right", w.single e)] }) rest known
  | .text t rest, known => one (fillForm (rowOf w.language "out").probe { text := t }) rest known
  | .act f args rest, known => one ((Raw.call f (w.value args)).shown ++ w.stop) rest known
  | .ret e rest, known => one ("return " ++ (w.value e).shown ++ w.stop) rest known
  | .leave rest, known => one ("return" ++ w.stop) rest known
  | .stop rest, known => one ("break" ++ w.stop) rest known
  | .next rest, known => one ("continue" ++ w.stop) rest known
  | .branch t yes no rest, known =>
    let (first, known) := linesFrom w (margin ++ "    ") yes known
    let (second, known) := linesFrom w (margin ++ "    ") no known
    let (lines, after) := linesFrom w margin rest known
    let filled := fun lines => if lines.isEmpty then [margin ++ "    pass"] else lines
    let whole := if w.block then
        [margin ++ "if " ++ w.test t ++ ":"] ++ filled first ++ (if no = .done then [] else [margin ++ "else:"] ++ filled second)
      else
        [margin ++ "if (" ++ w.test t ++ ")", margin ++ "{"] ++ first ++ [margin ++ "}"] ++
          (if no = .done then [] else [margin ++ "else", margin ++ "{"] ++ second ++ [margin ++ "}"])
    (whole ++ lines, after)
  | .loop t body rest, known =>
    let (first, known) := linesFrom w (margin ++ "    ") body known
    let (lines, after) := linesFrom w margin rest known
    let whole := if w.block then
        [margin ++ "while " ++ w.test t ++ ":"] ++ (if first.isEmpty then [margin ++ "    pass"] else first)
      else [margin ++ "while (" ++ w.test t ++ ")", margin ++ "{"] ++ first ++ [margin ++ "}"]
    (whole ++ lines, after)
where
  one (line : String) (rest : Program) (known : List String) : List String × List String :=
    let (lines, after) := linesFrom w margin rest known
    ((margin ++ line) :: lines, after)

/-- The head of a function. -/
def Writer.heads (w : Writer) (f : Function) : String :=
  let word := typeWord w.language
  if w.block then
    let parameters := f.parameters.map fun (x, t) => if t == .int then x ++ ": " ++ word t else x
    let answer := match f.answer with | some .int => " -> " ++ word .int | _ => ""
    "def " ++ f.name ++ "(" ++ ", ".intercalate parameters ++ ")" ++ answer ++ ":"
  else
    let parameters := if f.parameters.isEmpty then ["void"] else f.parameters.map fun (x, t) => word t ++ " " ++ x
    (match f.answer with | some t => word t | none => "void") ++ " " ++ f.name ++ "(" ++ ", ".intercalate parameters ++ ")"

/-- 1 where a function calls one that comes after it, which C asks a declaration for. -/
def ahead : List Function → Bool
  | [] => false
  | f :: rest => (Program.calls f.body).any (·.any fun name => rest.any (·.name == name)) || ahead rest

/-- The canonical source of a program. -/
def write (language : Language) (source : Source) : String :=
  let w : Writer := ⟨language, formsOf language⟩
  let whole := fun (lines : List String) => String.join (lines.map (· ++ "\n"))
  let body := fun (margin : String) (f : Function) => (linesFrom w margin f.body (f.parameters.map (·.1))).1
  let main := (linesFrom w (if w.block then "" else "    ") source.main []).1
  if w.block then
    let functions := source.functions.map fun f =>
      let lines := body "    " f
      w.heads f ++ "\n" ++ whole (if lines.isEmpty then ["    pass"] else lines) ++ "\n\n"
    let program := String.join functions ++ whole main
    let modules := ["ctypes", "math"].filter fun module => (program.splitOn (module ++ ".")).length != 1
    if modules.isEmpty then program
    else whole (modules.map ("import " ++ ·)) ++ (if source.functions.isEmpty then "\n" else "\n\n") ++ program
  else
    let functions := source.functions.map fun f => w.heads f ++ "\n{\n" ++ whole (body "    " f) ++ "}\n\n"
    let heads := if ahead source.functions then whole (source.functions.map fun f => w.heads f ++ ";") ++ "\n" else ""
    let program := heads ++ String.join functions ++ language.layout.head ++ "\n{\n" ++ whole main ++ "    return 0;\n}\n"
    (if (program.splitOn "int32_t").length == 1 then "" else "#include <stdint.h>\n") ++ "#include <stdio.h>\n\n" ++ program

/-- Each form that does not hold each of its operands once. A form that holds one twice would run a call in it twice. -/
def repeats (language : Language) : List String :=
  let forms := formsOf language
  let two := (forms.bins ++ forms.binsInt).map (·.2) ++ forms.cmps.map (·.2)
  let one := (forms.uns ++ forms.unsInt).map (·.2) ++ [forms.zero, forms.toWord, forms.toInt]
  ((two.filter fun form => form.holds "left" != 1 || form.holds "right" != 1) ++
    (one.filter fun form => form.holds "left" != 1)).map fun form =>
      s!"{language.name}'s form {form.shown} does not hold each operand once"

/-! ## The translation -/

/-- Each refusal of the lift for the bridge words that a source uses. An operator on signed words lifts through the
tables of those operators. -/
def refused (crossings : List LngLift.Crossing) (source target : Language) (program : Source) : List String :=
  program.words.eraseDups.flatMap fun (t, word) =>
    let rows := fun (language : Language) => if t == .int then language.signed else language.rows
    match LngLift.lift crossings ((rows source).map (·.side)) ((rows target).map (·.side)) source.name target.name word with
    | .error refusals => refusals
    | .ok j => if ((rows target).getD j default).side.transpiler == word then [] else [s!"{word} lifts to another row"]

/-- The source in the language of `target`, or each question and each refusal. -/
def translate (crossings : List LngLift.Crossing) (source target : Language) (text : String) : Except (List String) String :=
  match faults source ++ faults target ++ repeats source ++ repeats target with
  | [] =>
    match read source text with
    | .error questions => .error questions
    | .ok program =>
      match whole program ++ refused crossings source target program ++ refused crossings target source program with
      | [] =>
        if program.safe && reads target (write target program) program && reads source (write source program) program then
          .ok (write target program)
        else .error [s!"the {target.name} of this source does not read back as the same program"]
      | refusals => .error refusals
  | wrong => .error wrong

end LngText
