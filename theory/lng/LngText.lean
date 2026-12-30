import LngLift
import LngProgram
import Std.Data.HashMap
import Std.Data.HashSet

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

/-- A token: a name, a number, a text, one mark, or a line that starts with `#`. A `note` is a comment in a source of
Python, with 1 where it ends a line. -/
inductive Token
  | name (word : String)
  | num (shown : String)
  | text (value : String)
  | mark (word : String)
  | line (words : String)
  | note (beside : Bool) (remark : Remark)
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
  showWide : String
  showLong : String
  toWord : String
  toInt : String
  toWide : String
  toLong : String
  deriving Inhabited

/-- The statement that shows a value of a type. -/
def Layout.shows (layout : Layout) : Ty → String
  | .word => layout.showWord | .int => layout.showInt | .wide => layout.showWide | .long => layout.showLong

/-- The form that gives a value a type. -/
def Layout.gives (layout : Layout) : Ty → String
  | .word => layout.toWord | .int => layout.toInt | .wide => layout.toWide | .long => layout.toLong

/-- The layout of each language that this module reads and writes. -/
def layoutOf : String → Option Layout
  | "c" => some ⟨false, "int main(void)", "printf(\"%u\\n\", right);", "printf(\"%d\\n\", right);",
      "printf(\"%llu\\n\", right);", "printf(\"%lld\\n\", right);", "(uint32_t)left",
      "(int32_t)left", "(uint64_t)left", "(int64_t)left"⟩
  | "python" => some ⟨true, "", "print(right)", "print(right)", "print(right)", "print(right)", "left & 0xffffffff", "ctypes.c_int32(left).value",
      "left & 0xffffffffffffffff", "ctypes.c_int64(left).value"⟩
  | _ => none

def inName (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The marks of more than one character, the longest first. -/
def marks : List (List Char) :=
  ["<<=", ">>=", "...", "//=", "**=", "&&", "||", "<<", ">>", "<=", ">=", "==", "!=", "+=", "-=", "*=", "/=", "%=",
   "&=", "|=", "^=", "->", "++", "--", "//", "**", ":="].map String.toList

/-- The tokens of `source` from the line `place`. What no rule reads is a mark, which no form holds. -/
partial def tokensFrom (block : Bool) (place : Nat) (source : List Char) : List Placed :=
  match source with
  | [] => []
  | c :: rest =>
    let next := tokensFrom block
    if c == '\n' then next (place + 1) rest
    else if c == ' ' || c == '\t' || c == '\r' then next place rest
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

/-- The signs of the comments of a language. `own` is 1 where a comment with a sign at each end is a statement, and thus has
lines of its own. -/
structure Remarks where
  line : List Char
  open_ : List Char
  close : List Char
  own : Bool
  deriving Inhabited

/-- A comment in a source: its first line, 1 where no code stands before it on that line, its margin and its last line.
`closing` is 1 where a brace that closes a block stands right before it. -/
structure Note where
  line : Nat
  own : Bool
  margin : Nat
  last : Nat
  remark : Remark
  closing : Bool := false
  deriving Inhabited

/-- What stands before the first `close`, and what follows it. With `escapes`, a backslash takes the character after it with
it. -/
partial def until_ (close : List Char) (escapes : Bool) (source : List Char) : Option (List Char × List Char) :=
  if close.isPrefixOf source then some ([], source.drop close.length)
  else match source with
    | [] => none
    | '\\' :: c :: rest => if escapes then (until_ close escapes rest).map fun (text, after) => ('\\' :: c :: text, after)
      else (until_ close escapes (c :: rest)).map fun (text, after) => ('\\' :: text, after)
    | c :: rest => (until_ close escapes rest).map fun (text, after) => (c :: text, after)

/-- The code of a source with one space in the place of each comment, and the comments. Nothing in a comment changes. Each
line of the code keeps its number. -/
partial def parted (r : Remarks) (line : Nat) (own : Bool) (margin : Nat) (closing : Bool) (source : List Char) : List Char × List Note :=
  match source with
  | [] => ([], [])
  | '\n' :: rest =>
    let (code, notes) := parted r (line + 1) true 0 false rest
    ('\n' :: code, notes)
  | c :: rest =>
    let block := if r.open_.isPrefixOf source && (!r.own || own) then until_ r.close r.own (source.drop r.open_.length) else none
    let block := block.filter fun (_, after) => !r.own ||
      (match after.dropWhile (fun c => c == ' ' || c == '\t') with | [] | '\n' :: _ => true | after => r.line.isPrefixOf after)
    match block with
    | some (text, after) =>
      let last := line + text.count '\n'
      let (code, notes) := parted r last (own && !r.own) margin closing after
      (' ' :: text.filter (· == '\n') ++ code, ⟨line, own, margin, last, ⟨true, String.ofList text⟩, closing⟩ :: notes)
    | none =>
      if r.line.isPrefixOf source then
        let (text, after) := (source.drop r.line.length).span (· != '\n')
        let (code, notes) := parted r line false margin false after
        (code, ⟨line, own, margin, line, ⟨false, String.ofList text⟩, closing⟩ :: notes)
      else if c == '"' then
        let after := match readText rest with | some (_, after) => after | none => rest
        let (code, notes) := parted r line false margin false after
        (source.take (source.length - after.length) ++ code, notes)
      else if c == ' ' || c == '\t' then
        let (code, notes) := parted r line own (margin + 1) closing rest
        (c :: code, notes)
      else
        let (code, notes) := parted r line false margin (c == '}') rest
        (c :: code, notes)

/-- A source of C with each line that ends with a backslash joined to the next one (C11 5.1.1.2). The next line that ends
takes the ends that go, and so each line after it keeps its number. -/
def spliced (owed : Nat) : List Char → List Char
  | [] => []
  | '\\' :: '\n' :: rest => spliced (owed + 1) rest
  | '\n' :: rest => '\n' :: List.replicate owed '\n' ++ spliced 0 rest
  | c :: rest => c :: spliced owed rest

/-- 1 where C joins a line that ends with the text to the next one. -/
def joins (text : String) : Bool :=
  let last := (text.toList.reverse.dropWhile fun c => c == ' ' || c == '\t')
  last.head? == some '\\' || ['/', '?', '?'].isPrefixOf last

/-- 1 where a line ends with the closing sign and with no, one or more signs of a line after it. -/
def seemsClosed (r : Remarks) (text : String) : Bool :=
  let sign := (' ' :: r.line).reverse
  let rec bare_ : Nat → List Char → List Char
    | 0, last => last
    | bound + 1, last => if sign.isPrefixOf last then bare_ bound (last.drop sign.length) else last
  r.close.reverse.isPrefixOf (bare_ text.length text.toList.reverse)

/-- The comments of a language whose comment with two signs is a statement. The same comment can
stand at the end of a line, behind the sign of a line. Each line of it then starts with that sign. A line in it that seems to close it has one more
sign of a line at its end. That sign twice starts a text that would read
so. A text that would take the next line of C into it gets a sign at each end. -/
partial def gathered (r : Remarks) (notes : List Note) : List Note :=
  match notes with
  | [] => []
  | n :: rest =>
    let line := fun (text : String) => { n with remark := if joins text then ⟨true, text ++ " "⟩ else ⟨false, text⟩ } :: gathered r rest
    let text := n.remark.text
    let close := String.ofList r.close
    if !r.own || n.remark.block then n :: gathered r rest
    else if text.startsWith (" " ++ String.ofList r.open_) then
      let rec whole : Nat → String → Nat → List Note → Option (Note × List Note)
        | 0, _, _, _ => none
        | bound + 1, text, last, others =>
          if text.endsWith close then some ({ n with remark := ⟨true, String.ofList (text.toList.take (text.length - close.length))⟩, last := last }, others)
          else match others with
            | m :: more =>
              if m.own && !m.remark.block && m.line == last + 1 then
                let text := if seemsClosed r text then String.ofList (text.toList.take (text.length - r.line.length - 1)) else text
                whole bound (text ++ "\n" ++ m.remark.text) m.line more
              else none
            | [] => none
      match whole (rest.length + 1) (String.ofList (text.toList.drop (r.open_.length + 1))) n.line rest with
      | some (made, others) => made :: gathered r others
      | none => line text
    else if text.startsWith (" " ++ String.ofList r.line) then line (String.ofList (text.toList.drop (r.line.length + 1)))
    else line text

/-- The comment at the top of a source, and the others. The code starts at the line `code`, and `headed` is 1 where a line
of `#` or an import starts it. Then each line before it is at the top. Else a blank line ends the top. -/
def topNotes (headed : Bool) (code : Option Nat) (notes : List Note) : List Remark × List Note :=
  let before := fun (n : Note) => (code.map fun line => decide (n.line < line)).getD true
  let rec split : List Note → List Note × List Note
    | [] => ([], [])
    | [n] => if (code.map fun line => decide (n.last + 1 < line)).getD false then ([n], []) else ([], [n])
    | n :: m :: rest => if n.last + 1 < m.line then ([n], m :: rest)
      else match split (m :: rest) with
        | ([], _) => ([], n :: m :: rest)
        | (first, after) => (n :: first, after)
  let (front, back) := notes.span before
  if headed then (front.map (·.remark), back)
  else let (first, after) := split front; (first.map (·.remark), after ++ back)

/-- The bridge words of a declaration that change no output. The first list has those of a function, and the second one has
those of a variable. The third one has each of them, with the one that C writes after the star of a pointer. -/
def unitWords : List String := ["file_unit", "global_unit", "unit_copy", "declare_constant"]

def valueWords : List String := ["declare_constant", "declare_temporary"]

def markWords : List String := ["declare_constant", "declare_temporary", "file_unit", "global_unit", "unit_copy", "address_constant"]

/-- The bridge word that a language writes as `word`. -/
def bridgeOf (said : List (String × String)) (word : String) : Option String := (said.find? (·.2 == word)).map (·.1)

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
  step : String
  answer : String
  key : String
  deriving Inhabited

/-- A language: its canonical table, the tables of its operators on signed words, on wides and on signed wides, its dirty
table and its layout. -/
structure Language where
  name : String
  rows : List Row
  signed : List Row
  wide : List Row
  long : List Row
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
  (tableOf text).map fun cell => ⟨cell "defect", cell "symbol", cell "form", cell "refuses", cell "step", cell "answer", cell "key"⟩

def crossingsOf (text : String) : List LngLift.Crossing :=
  (tableOf text).map fun cell => ⟨cell "word", cell "type", cell "anchor", cell "target"⟩

/-- The row that bridges to `word`. -/
def rowIn (rows : List Row) (word : String) : Row := (rows.find? (·.side.transpiler == word)).getD default

def rowOf (language : Language) (word : String) : Row := rowIn language.rows word

/-- The rows of the operators on the values of a type. -/
def rowsFor (language : Language) : Ty → List Row
  | .word => language.rows | .int => language.signed | .wide => language.wide | .long => language.long

/-- The word of a language for a type. -/
def typeWord (language : Language) (t : Ty) : String := (rowOf language t.word_).side.word

/-- The signs of the comments, from the rows of the language. -/
def remarksOf (language : Language) : Remarks :=
  let signs := ((rowOf language "program_note").side.word.splitOn " ").map String.toList
  ⟨(rowOf language "step_note").side.word.toList, signs.getD 0 [], signs.getD 1 [], language.layout.block⟩

/-- A language in the flavor of an author or an institution: its dirty table with the rows of the flavor over it. A row of
the flavor takes the place of each row with the same defect, and of each row for the same step. -/
def flavored (language : Language) (flavor : List Defect) : Language :=
  let steps := (flavor.map (·.step)).filter (· != "")
  { language with dirty := flavor ++ language.dirty.filter fun d => !steps.contains d.step && !flavor.any (·.defect == d.defect) }

/-- The forms of an author in a language, each with its key. -/
def keyed (language : Language) : List (String × String) := (language.dirty.filter (·.key != "")).map fun d => (d.key, d.defect)

/-- The key of a form of an author. -/
def keyOf (language : Language) (form : String) : Option String := ((keyed language).find? (·.2 == form)).map (·.1)

/-- The form of an author for a key. -/
def formOf (language : Language) (key : String) : Option String := (keyed language).lookup key

/-- A form of an author in `source`, as the form with the same key in `target`. -/
def carry (source target : Language) (form : String) : Option String := (keyOf source form).bind (formOf target)

/-- 1 where the forms of an author in two languages are the same set of keys, with no key and no form twice. -/
def sameKeys (source target : Language) : Bool :=
  let ours := keyed source
  let theirs := keyed target
  decide (ours.map (·.1)).Nodup && decide (ours.map (·.2)).Nodup && decide (theirs.map (·.1)).Nodup && decide (theirs.map (·.2)).Nodup &&
    ours.all (fun f => (theirs.map (·.1)).contains f.1) && theirs.all (fun f => (ours.map (·.1)).contains f.1)

/-- The refusal where the forms of an author do not go to the other language and back. -/
def unpaired (source target : Language) : List String :=
  if sameKeys source target then [] else [s!"the flavor in {source.name} and the one in {target.name} do not have the same keys, each of them once"]

/-- Each step that C leaves open, and the answers that the transpiler can carry. `stop` ends the run in each language, and
`ask` is a question. `extern` gives an inline function a definition for the other files.
`wrap` gives a signed sum past its type its low 32 places, and `left` gives an expression the order from left to right. -/
def openSteps : List (String × List String) :=
  [("signed_past", ["stop", "wrap"]), ("quotient_past", ["stop"]), ("shift_past", ["stop"]), ("zero_divisor", ["stop"]), ("count_past", ["stop"]), ("unset_read", ["stop"]), ("index_past", ["stop"]),
   ("size_below", ["stop"]), ("order", ["ask", "left"]), ("inline_alone", ["ask", "extern"])]

/-- The answer of a language to a step that it leaves open. -/
def answerOf (language : Language) (step : String) : String := ((language.dirty.find? (·.step == step)).map (·.answer)).getD ""

/-- The steps of C with no answer in its dirty table, or with one that the transpiler does not carry. -/
def unanswered (language : Language) : List String :=
  if language.layout.block then []
  else
    let rows := language.dirty.filter (·.step != "")
    (openSteps.filter fun (step, _) => !rows.any (·.step == step)).map (fun (step, _) => s!"{language.name}'s dirty table has no answer for {step}") ++
      rows.filterMap fun d =>
        if ((openSteps.lookup d.step).getD []).contains d.answer then none
        else some s!"{language.name}'s dirty table answers {d.step} with {d.answer}, which the transpiler does not carry"

/-- The faults of a dirty table against its canonical table: the three laws of a defect legend. -/
def faults (language : Language) : List String :=
  let rows := Ty.all.flatMap (rowsFor language)
  let symbols := rows.map (·.side.word)
  let form := fun text => bare (tokensOf language.layout.block text)
  let canonical := (language.layout.head :: Ty.all.map language.layout.shows).map form ++ rows.map (fun r => form r.probe)
  let defects := language.dirty.map (fun d => form d.defect)
  unanswered language ++ language.dirty.filterMap fun d =>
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
  let words := Ty.all.flatMap fun t =>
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
  | at_ (name : String) (indexes : Raw)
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

/-- A number of C without its suffix, 1 where the suffix has a `u`, and 1 where it has `ll`. A suffix of one `l` has other
places on each system, and so it stays with the number, which then has no reading. -/
def suffixOf (word : List Char) : List Char × Bool × Bool :=
  let ends := fun (last : String) => (last.toList.reverse).isPrefixOf word.reverse
  let cut := fun (n : Nat) => word.take (word.length - n)
  if ["ull", "ULL", "uLL", "Ull", "llu", "LLU", "llU", "LLu"].any ends then (cut 3, true, true)
  else if ["ll", "LL"].any ends then (cut 2, false, true)
  else if ["u", "U"].any ends then (cut 1, true, false) else (word, false, false)

/-- The value of a number. A number that starts with 0 and has more digits is octal in C, and has no reading here. -/
def numberOf (block : Bool) (shown : String) : Option Raw :=
  let word := shown.toList
  let (body, suffixed, long) := if block then (word, false, false) else suffixOf word
  let (hex, value) := match body with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (true, digits 16 rest)
    | ['0'] => (false, some 0)
    | '0' :: _ => (false, none)
    | _ => (false, digits 10 body)
  match value with
  | some n =>
    -- C 6.4.4.1: with no suffix, a number has the first type that holds it. One of base 16 can have a type with no sign, and
    -- one of base 10 cannot
    let unsigned := block || suffixed || (hex && ((!long && 2147483648 ≤ n && n < 4294967296) || 9223372036854775808 ≤ n))
    if n < (if unsigned then 18446744073709551616 else 9223372036854775808) then some (.num n unsigned shown) else none
  | none => none

/-- The type of a number of C (C11 6.4.4.1 paragraph 5). -/
def typeOfNumber (n : Nat) (unsigned : Bool) (shown : String) : Ty :=
  let long := (suffixOf shown.toList).2.2
  if unsigned then (if long || 4294967296 ≤ n then .wide else .word) else if long || 2147483648 ≤ n then .long else .int

/-- The type that a number has with nothing around it. A number that is not below 0 has a type with no sign, and one below 0
has a signed type. Each has 32 places where they hold it. -/
def naturalType (n : Int) : Ty :=
  if 0 ≤ n then (if n < 4294967296 then .word else .wide) else if -2147483648 ≤ n then .int else .long

/-- The type with the same places and no sign. -/
def _root_.LngProgram.Ty.plain : Ty → Ty
  | .word | .int => .word
  | .wide | .long => .wide

/-- The mark of a cast of C to a type. -/
def castMark : Ty → String
  | .word => "(uint32_t)" | .int => "(int32_t)" | .wide => "(uint64_t)" | .long => "(int64_t)"

/-- The name of the class of a chain for a type, and that of its cast. -/
def className : Ty → String
  | .word => "U32" | .int => "I32" | .wide => "U64" | .long => "I64"

def linkCast : Ty → String
  | .word => "u32" | .int => "i32" | .wide => "u64" | .long => "i64"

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

/-- The name of a function of a chain on a value. It is the bridge word of its operator, with `r_` before it where the
value is the right side. -/
def linkName (word : String) : String := if word == "not" then "not_" else word

/-- The letter of the module struct for a signed type. -/
def packLetter (t : Ty) : String := if t.places == 64 then "q" else "i"

/-- The mark of the form that gives an int where a signed type holds it. -/
def fitMark (t : Ty) : String := "struct " ++ packLetter t

/-- The start of the form that gives an int where the places of a signed type hold it, and stops where they do not. -/
def fitText (t : Ty) : String := s!"struct.unpack(\"{packLetter t}\", struct.pack(\"{packLetter t}\", "

def fitStart (t : Ty) : List Token := bare (tokensOf true (fitText t))

def fitEnd : List Token := bare (tokensOf true "))[0]")

/-- The signed remainder of Python. It stops where the quotient does not fit, since C gives the remainder no value there. -/
def remainderText (t : Ty) : String :=
  if t.places == 64 then "(lambda a, b: struct.pack(\"q\", int(fractions.Fraction(a, b))) and a - b * int(fractions.Fraction(a, b)))"
  else "(lambda a, b: struct.pack(\"i\", int(a / b)) and int(math.fmod(a, b)))"

def remainderForm (t : Ty) : List Token := bare (tokensOf true (remainderText t))

def remainderMark (t : Ty) : String := "fmod " ++ packLetter t

/-- The mark of a count that Python checks: `range(32).index(x)` is `x`, and it stops where `x` is not below 32. The number
is that of the places of the word. -/
def countMark (t : Ty) : String := s!"range({t.places}).index"

/-- The type of a note of Python and the words of its declaration, where `placed` starts with
`typing.Annotated[<type>, "<word>", ...]`. What follows the note stays after the type. -/
def unwrapped (said : List (String × String)) (placed : List Placed) : List Placed × List String :=
  let rec inner : Nat → List Placed → Option (List Placed × List Placed)
    | _, [] => none
    | depth, p :: rest =>
      if depth == 0 && p.token == .mark "," then some ([], rest)
      else
        let depth := if p.token == .mark "[" || p.token == .mark "(" then depth + 1 else if p.token == .mark "]" || p.token == .mark ")" then depth - 1 else depth
        (inner depth rest).map fun (first, after) => (p :: first, after)
  let rec list : List Placed → Option (List String × List Placed)
    | ⟨.text word, _⟩ :: ⟨.mark "]", _⟩ :: after => (bridgeOf said (quoted word)).map fun mark => ([mark], after)
    | ⟨.text word, _⟩ :: ⟨.mark ",", _⟩ :: rest => (bridgeOf said (quoted word)).bind fun mark => (list rest).map fun (more, after) => (mark :: more, after)
    | _ => none
  match placed with
  | ⟨.name "typing", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "Annotated", _⟩ :: ⟨.mark "[", _⟩ :: rest =>
    match (inner 0 rest).bind fun (type, rest) => (list rest).map fun (marks, after) => (type ++ after, marks) with
    | some made => made
    | none => (placed, [])
  | _ => (placed, [])

/-- The mark of a value that a step leaves behind: `x++` in C, and `(x, x := x + 1)[0]` in Python. -/
def beforeMark : String := "before"

/-- The operator that an assignment holds: `none` for a plain one. None where the mark is no assignment. -/
def assignMark (mark : String) : Option (Option String) :=
  if mark == "=" then some none
  else if ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="].contains mark then some (some (String.ofList mark.toList.dropLast))
  else none

/-- What follows `form` at the start of `placed`. -/
def past (form : List Token) (placed : List Placed) : Option (List Placed) :=
  if bare (placed.take form.length) == form then some (placed.drop form.length) else none

mutual

/-- An operand with each link of a chain after it. -/
partial def operand (syntax_ : Syntax_) (source : List Placed) : Option (Raw × List Placed) :=
  (single syntax_ source).bind fun (raw, rest) =>
    if syntax_.block then links syntax_ raw rest
    else match rest with
      | ⟨.mark "++", _⟩ :: after => some (.bin beforeMark raw (.name "+"), after)
      | ⟨.mark "--", _⟩ :: after => some (.bin beforeMark raw (.name "-"), after)
      | _ => some (raw, rest)

/-- The links of a chain: a dot, a name and at most one argument. -/
partial def links (syntax_ : Syntax_) (raw : Raw) (source : List Placed) : Option (Raw × List Placed) :=
  match source with
  | ⟨.mark ".", _⟩ :: ⟨.name word, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    match arguments syntax_ rest with
    | some (.none, after) => links syntax_ (.un ("." ++ word) raw) after
    | some (.arg only .none, after) => links syntax_ (.bin ("." ++ word) raw only) after
    | _ => none
  | _ => some (raw, source)

/-- The indexes after the name of an array. -/
partial def indexes (syntax_ : Syntax_) (source : List Placed) : Option (Raw × List Placed) :=
  match source with
  | ⟨.mark "[", _⟩ :: rest =>
    match expression syntax_ rest with
    | some (raw, ⟨.mark "]", _⟩ :: after) => (indexes syntax_ after).map fun (more, after) => (.arg raw more, after)
    | _ => none
  | _ => some (.none, source)

/-- An operand: a name, a number, a call, an operand under a mark, or an expression in parentheses. -/
partial def single (syntax_ : Syntax_) (source : List Placed) : Option (Raw × List Placed) :=
  match source with
  | ⟨.name "struct", _⟩ :: _ =>
    if !syntax_.block then none
    else [Ty.int, .long].findSome? fun t => match (past (fitStart t) source).bind (expression syntax_) with
      | some (raw, rest) => (past fitEnd rest).map (.un (fitMark t) raw, ·)
      | none => none
  | ⟨.name "range", _⟩ :: ⟨.mark "(", _⟩ :: ⟨.num n, _⟩ :: ⟨.mark ")", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "index", _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    match expression syntax_ rest with
    | some (raw, ⟨.mark ")", _⟩ :: after) => if syntax_.block then some (.un s!"range({n}).index" raw, after) else none
    | _ => none
  | ⟨.name "yield", _⟩ :: ⟨.name f, at_⟩ :: ⟨.mark "(", _⟩ :: rest =>
    if syntax_.block then (arguments syntax_ rest).map fun (args, after) => (.un "yield" (.call f args), after)
    else some (.name "yield", ⟨.name f, at_⟩ :: ⟨.mark "(", at_⟩ :: rest)
  | ⟨.name x, _⟩ :: ⟨.mark "[", at_⟩ :: rest =>
    (indexes syntax_ (⟨.mark "[", at_⟩ :: rest)).map fun (raw, after) => (.at_ x raw, after)
  | ⟨.name "not", _⟩ :: rest =>
    -- Python's not holds less than a comparison, and so it takes a whole comparison
    if syntax_.block then (binary syntax_ 4 rest).map fun (raw, after) => (.un "not" raw, after) else none
  | ⟨.name "ctypes", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name held, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    if held != "c_int32" && held != "c_int64" then none
    else match expression syntax_ rest with
    | some (raw, ⟨.mark ")", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "value", _⟩ :: after) =>
      if syntax_.block then some (.un ("ctypes." ++ held) raw, after) else none
    | _ => none
  | ⟨.name "fractions", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "Fraction", _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    if syntax_.block then (arguments syntax_ rest).map fun (args, after) => (.call "fractions.Fraction" args, after) else none
  | ⟨.name "math", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "fmod", _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    if syntax_.block then (arguments syntax_ rest).map fun (args, after) => (.call "math.fmod" args, after) else none
  | ⟨.name word, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    (arguments syntax_ rest).map fun (args, after) =>
      match syntax_.block, word, args with
      | true, "abs", .arg only .none => (.un "abs" only, after)
      | true, "int", .arg only .none => (.un "int" only, after)
      | true, _, .arg only .none => if (Ty.all.map className).contains word then (.un word only, after) else (.call word args, after)
      | _, _, _ => (.call word args, after)
  | ⟨.name word, _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "_length_", _⟩ :: rest => if syntax_.block then some (.un "length" (.name word), rest) else none
  | ⟨.name word, _⟩ :: rest => some (.name word, rest)
  | ⟨.num shown, _⟩ :: rest => (numberOf syntax_.block shown).map (·, rest)
  | ⟨.mark "(", _⟩ :: ⟨.name x, _⟩ :: ⟨.mark ":=", _⟩ :: rest =>
    match if syntax_.block then expression syntax_ rest else none with
    | some (raw, ⟨.mark ")", _⟩ :: after) => some (.bin ":=" (.name x) raw, after)
    | _ => none
  | ⟨.mark "(", _⟩ :: ⟨.name x, _⟩ :: ⟨.mark ",", _⟩ :: ⟨.name y, _⟩ :: ⟨.mark ":=", _⟩ :: rest =>
    match if syntax_.block && x == y then expression syntax_ rest else none with
    | some (raw, ⟨.mark ")", _⟩ :: ⟨.mark "[", _⟩ :: ⟨.num "0", _⟩ :: ⟨.mark "]", _⟩ :: after) => some (.bin beforeMark (.name x) raw, after)
    | _ => none
  | ⟨.mark "(", _⟩ :: ⟨.name "lambda", _⟩ :: _ =>
    if !syntax_.block then none
    else [Ty.int, .long].findSome? fun t => match past (remainderForm t) source with
      | some (⟨.mark "(", _⟩ :: rest) => match arguments syntax_ rest with
        | some (.arg l (.arg r .none), after) => some (.bin (remainderMark t) l r, after)
        | _ => none
      | _ => none
  | ⟨.mark "(", _⟩ :: rest =>
    match if syntax_.block then none else typeAt syntax_.types rest with
    | some (t, ⟨.mark ")", _⟩ :: after) =>
      (operand syntax_ after).map fun (raw, after) => (.un (castMark t) raw, after)
    | some _ => none
    | none =>
      match expression syntax_ rest with
      | some (raw, ⟨.mark ")", _⟩ :: after) => some (raw, after)
      | _ => none
  | ⟨.mark mark, _⟩ :: rest =>
    if mark == "-" || mark == "~" || ((mark == "!" || mark == "++" || mark == "--") && !syntax_.block) then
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
    | ⟨.mark mark, at_⟩ :: rest =>
      -- an assignment of C is a value too, and it takes all that follows it
      match if syntax_.block then none else assignMark mark with
      | some _ => (expression syntax_ rest).map fun (raw, after) => (.bin (mark ++ " as a value") first raw, after)
      | none => some (first, ⟨.mark mark, at_⟩ :: rest)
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
  | .bin ":=" left right => "(" ++ left.shown ++ " := " ++ right.shown ++ ")"
  | .bin "before" left (.name "+") => left.shown ++ "++"
  | .bin "before" left (.name "-") => left.shown ++ "--"
  | .bin "before" left right => "(" ++ left.shown ++ ", " ++ left.shown ++ " := " ++ right.shown ++ ")[0]"
  | .bin "= as a value" left right => "(" ++ left.shown ++ " = " ++ right.shown ++ ")"
  | .bin "fmod i" left right => remainderText .int ++ "(" ++ left.shown ++ ", " ++ right.shown ++ ")"
  | .bin "fmod q" left right => remainderText .long ++ "(" ++ left.shown ++ ", " ++ right.shown ++ ")"
  | .bin mark left right =>
    if mark.startsWith "." then left.shown ++ mark ++ "(" ++ right.shown ++ ")"
    else left.side ++ " " ++ mark ++ " " ++ right.side
  | .un "abs" left => "abs(" ++ left.shown ++ ")"
  | .un "int" left => "int(" ++ left.shown ++ ")"
  | .un "ctypes.c_int32" left => "ctypes.c_int32(" ++ left.shown ++ ").value"
  | .un "ctypes.c_int64" left => "ctypes.c_int64(" ++ left.shown ++ ").value"
  | .un "struct i" left => fitText .int ++ left.shown ++ "))[0]"
  | .un "struct q" left => fitText .long ++ left.shown ++ "))[0]"
  | .un "length" left => left.shown ++ "._length_"
  | .un "yield" left => "(yield " ++ left.shown ++ ")"
  | .un mark left =>
    if mark.startsWith "." then left.shown ++ mark ++ "()"
    else if mark.startsWith "range(" || (Ty.all.map className).contains mark then mark ++ "(" ++ left.shown ++ ")"
    else mark ++ (if mark == "not" then " " else "") ++ left.side
  | .at_ x indexes => x ++ String.join (indexes.list.map fun i => "[" ++ i ++ "]")
  | .pick false test yes no => test.side ++ " ? " ++ yes.side ++ " : " ++ no.side
  | .pick true test yes no => yes.side ++ " if " ++ test.side ++ " else " ++ no.side
  | .call f args => f ++ "(" ++ ", ".intercalate args.list ++ ")"
  | .arg first _ => first.shown
  | .none => ""

partial def Raw.side : Raw → String
  | .bin mark left right =>
    if mark.startsWith "." || ["fmod i", "fmod q", ":=", "before", "= as a value"].contains mark then (Raw.bin mark left right).shown else "(" ++ (Raw.bin mark left right).shown ++ ")"
  | .pick block test yes no => "(" ++ (Raw.pick block test yes no).shown ++ ")"
  | .un mark left =>
    if (["length", "abs", "int", "ctypes.c_int32", "ctypes.c_int64", "struct i", "struct q", "yield"] ++ Ty.all.map className).contains mark || mark.startsWith "." || mark.startsWith "range(" then (Raw.un mark left).shown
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
  | .at_ x i, .at_ y j, held => if x == y then i.against j held else Option.none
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
  | .un _ l | .call _ l | .at_ _ l => l.holds gap
  | .pick _ t a b => t.holds gap + a.holds gap + b.holds gap
  | _ => 0

/-- The forms of a language, each read once from the probe of its row. `said` holds each bridge word of a declaration with the
word of the language. `turns` holds the words of a loop with a step, and `wraps`
is 1 in the flavor of an author whose signed sums wrap. The writer keeps the functions that run as a chain
in `chains`, and 1 in `inChain` where it writes one of them. -/
structure Forms where
  syntax_ : Syntax_
  bins : List (Bin × Raw)
  uns : List (Un × Raw)
  cmps : List (Cmp × Raw)
  zero : Raw
  binsInt : List (Bin × Raw)
  unsInt : List (Un × Raw)
  binsWide : List (Bin × Raw)
  unsWide : List (Un × Raw)
  binsLong : List (Bin × Raw)
  unsLong : List (Un × Raw)
  updates : List (Bin × String)
  toWord : Raw
  toInt : Raw
  toWide : Raw
  toLong : Raw
  said : List (String × String)
  remarks : Remarks
  turns : List String
  wraps : Bool
  chains : List String := []
  inChain : Bool := false
  deriving Inhabited

def Forms.binsOf (forms : Forms) : Ty → List (Bin × Raw)
  | .word => forms.bins | .int => forms.binsInt | .wide => forms.binsWide | .long => forms.binsLong

def Forms.unsOf (forms : Forms) : Ty → List (Un × Raw)
  | .word => forms.uns | .int => forms.unsInt | .wide => forms.unsWide | .long => forms.unsLong

def Forms.to (forms : Forms) : Ty → Raw
  | .word => forms.toWord | .int => forms.toInt | .wide => forms.toWide | .long => forms.toLong

/-- The form of an operator on the values of a type. -/
def Forms.bin (forms : Forms) (t : Ty) (op : Bin) : Raw := ((forms.binsOf t).lookup op).getD default

def Forms.un (forms : Forms) (t : Ty) (op : Un) : Raw := ((forms.unsOf t).lookup op).getD default

/-- The types that write an operator in the form that `t` has for it. -/
def Forms.alike (forms : Forms) (t : Ty) (op : Bin) : List Ty := Ty.all.filter fun u => forms.bin u op == forms.bin t op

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
    binsWide := Bin.all.map fun op => (op, formIn syntax_ language.wide op.word)
    unsWide := Un.all.map fun op => (op, formIn syntax_ language.wide op.word)
    binsLong := Bin.all.map fun op => (op, formIn syntax_ language.long op.word)
    unsLong := Un.all.map fun op => (op, formIn syntax_ language.long op.word)
    updates := Bin.all.map fun op => (op, updateOf language op.assign)
    toWord := read language.layout.toWord
    toInt := read language.layout.toInt
    toWide := read language.layout.toWide
    toLong := read language.layout.toLong
    said := markWords.map fun word => (word, (rowOf language word).side.word)
    remarks := remarksOf language
    turns := (rowOf language "loop_next").side.word.splitOn " "
    wraps := answerOf language "signed_past" == "wrap" }

/-! ## An expression to the program -/

/-- One array in a function. `sizes` holds each of its sizes where it is a constant. A parameter does not know its first
size. `unset` is 1 for a Python array whose elements are objects, so that it can hold one with no value. -/
structure Array_ where
  name : String
  type : Ty
  sizes : List (Option Nat)
  parameter : Bool
  unset : Bool := false
  deriving Inhabited

/-- What the reader knows of the names in an expression. `chains` holds the functions of Python that run as a chain. -/
structure Names where
  types : List (String × Ty)
  functions : List Function
  arrays : List Array_
  chains : List String
  consts : List String
  foreign : List String
  deriving Inhabited

/-- An expression, and 1 where its place gives its type: a number of Python, or a comparison there. The error is a
question, and it is empty where the tables do not hold the expression. -/
abbrev Made := Except String (Expr × Bool)

def condition : Expr → Bool
  | .cmp .. | .unless _ | .both .. | .either .. => true
  | _ => false

/-- The value of a whole number in the type `t`. -/
def wrapTo (t : Ty) (n : Int) : Int := if t.signed then n.bmod (2 ^ t.places) else n.emod (2 ^ t.places)

/-- The type that C gives two values of an operator (C11 6.3.1.8). The type with more places comes first. Where the places
are the same, the type with no sign comes first. -/
def commonType (a b : Ty) : Ty :=
  let rank : Ty → Nat | .int => 0 | .word => 1 | .long => 2 | .wide => 3
  if rank b ≤ rank a then a else b

/-- The expression in the type `t`. The two languages write some values of one type in the same way, and each such
value takes one form here. -/
def castTo (t : Ty) (e : Expr) : Expr :=
  if e.type == t then e
  else match e with
    | .num _ n => .num t (wrapTo t n)
    -- A value that goes to a type of as many places or more, and back, is itself. A comparison is 0 or 1 in each type, and
    -- so only its last cast stays
    | .cast u e => if e.type == t && (t.places ≤ u.places || condition e) then e else if condition e then .cast t e else .cast t (.cast u e)
    | _ => .cast t e

def other : Cmp → Cmp
  | .lt => .ge | .ge => .lt | .gt => .le | .le => .gt | .eq => .ne | .ne => .eq

/-- The expression as a condition. A value there is true where it is not 0, in C and in Python. -/
def tested (e : Expr) : Expr :=
  if condition e then e
  else match e with
    | .num _ n => let t := naturalType n; .cmp .ne t (.num t n) (.num t 0)
    | _ => .cmp .ne e.type e (.num e.type 0)

def negated : Expr → Expr
  | .cmp op t l r => .cmp (other op) t l r
  | e => .unless e

/-- The count of a shift of C. A count below 0 is a word past the places of each type, and neither has a value. -/
def counted : Expr → Expr
  | .num _ n => if n < 0 then .num .word (n.emod 4294967296) else .num (naturalType n) n
  | e => e

/-- A signed sum, difference or product that wraps: the low places of the one on two words with no sign. -/
def wrapping (t : Ty) (op : Bin) (l r : Expr) : Expr := .cast t (.bin op t.plain (castTo t.plain l) (castTo t.plain r))

/-- The operator and the two signed sides of one that wraps. -/
def wrapOf : Expr → Option (Bin × Expr × Expr)
  | .cast t (.bin op u l r) =>
    let side : Expr → Option Expr
      | .cast v e => if v == u && e.type == t then some e else none
      | .num _ n => some (.num t (wrapTo t n))
      | _ => none
    if t.signed && u == t.plain && (op == .add || op == .sub || op == .mul) then do return (op, ← side l, ← side r) else none
  | _ => none

/-- An operator of C on two values, after the conversions of C11 6.3.1.8. -/
def joined (wraps : Bool) (op : Bin) (l r : Expr) : Expr :=
  if op.shifts then .bin op l.type l (counted r)
  else
    let t := commonType l.type r.type
    let (l, r) := (castTo t l, castTo t r)
    if wraps && t.signed && (op == .add || op == .sub || op == .mul) then wrapping t op l r else .bin op t l r

/-- The statement of C that an operator with `=` is. C takes the operator on the common type of the two values, and gives the
variable the low places of its answer. -/
def updated (wraps : Bool) (op : Bin) (t : Ty) (x : String) (e : Expr) : Program :=
  if t == .word && (op.shifts || commonType t e.type == .word) then .update op x (if op.shifts then counted e else castTo .word e) .done
  else .set t x (castTo t (joined wraps op (.var t x) e)) .done

def argumentsOf : Expr → List Expr
  | .arg first rest => first :: argumentsOf rest
  | _ => []

def argumentChain : List Expr → Expr
  | [] => .none
  | first :: rest => .arg first (argumentChain rest)

partial def rawArguments : Raw → List Raw
  | .arg first rest => first :: rawArguments rest
  | _ => []

/-- A call with its arguments, where `convert` takes an argument to the type of its parameter. An array goes as itself. -/
def callOf (names : Names) (convert : Ty → Raw → Except String Expr) (name : String) (args : List Raw) :
    Except String (Function × Expr) :=
  match called names.functions name with
  | none => .error s!"the function {name}"
  | some f =>
    if f.parameters.length != args.length then .error s!"{name} with {args.length} arguments"
    else do
      let made ← (f.parameters.zip args).mapM fun (p, a) =>
        if !p.array then convert p.type a
        else match a with
          | .name x => match names.arrays.find? (·.name == x) with
            | some held =>
              if held.type == p.type && held.sizes.drop 1 == p.rows.map some then .ok (Expr.ref p.type x)
              else .error s!"{x}, an array of another type"
            | none => .error s!"{x} where an array belongs"
          | _ => .error ""
      return (f, argumentChain made)

/-- The indexes of an element, one for each size of its array. No index has a sign here. One of C that is less than 0 thus
lies past its size, where C gives no value. -/
def placeIn (held : Array_) (indexes : List Expr) : Except String Expr :=
  if indexes.length != held.sizes.length then .error s!"{held.name} with {indexes.length} indexes"
  else if indexes.any (fun i => i.type.places == 64) then .error s!"an index of {held.name} on 64 places"
  else .ok (argumentChain (indexes.map (castTo .word)))

def arrayOf (names : Names) (x : String) : Except String Array_ :=
  match names.arrays.find? (·.name == x) with
  | some held => .ok held
  | none => .error s!"{x}, which is no array here"

/-- The type of a variable that an expression changes. -/
def changing (names : Names) (x : String) : Except String Ty :=
  if names.consts.contains x then .error s!"a second value of {x}, which is const"
  else if names.foreign.contains x then .error s!"{x}, which is another variable in a function of Python with no global"
  else if names.arrays.any (·.name == x) then .error s!"{x}, an array where a value belongs"
  else match names.types.lookup x with
    | some t => .ok t
    | none => .error s!"{x}, which has no value on a line before it"

/-- An expression of C. Each value there has one type. -/
partial def exprC (forms : Forms) (names : Names) (raw : Raw) : Except String Expr := do
  match raw with
  | .name x =>
    if names.arrays.any (·.name == x) then .error s!"{x}, an array where a value belongs"
    return .var ((names.types.lookup x).getD .word) x
  | .at_ x indexes =>
    let held ← arrayOf names x
    let places ← (rawArguments indexes).mapM (exprC forms names)
    return .at_ held.type x (← placeIn held places)
  | .bin "before" (.name x) (.name sign) =>
    let t ← changing names x
    if forms.wraps && t.signed then .error s!"the value of {x} before a step that can wrap"
    return .post (if sign == "+" then .add else .sub) t x
  | .un "++" (.name x) =>
    let t ← changing names x
    return .assign t x (castTo t (joined forms.wraps .add (.var t x) (.num .int 1)))
  | .un "--" (.name x) =>
    let t ← changing names x
    return .assign t x (castTo t (joined forms.wraps .sub (.var t x) (.num .int 1)))
  | .bin "/" (.call "sizeof" (.arg (.name x) .none)) (.call "sizeof" (.arg (.at_ y (.arg _ .none)) .none)) =>
    let held ← arrayOf names x
    -- the size of an argument is that of a pointer
    if x == y && !held.parameter then return .length x else .error ""
  | .num n unsigned shown => return .num (typeOfNumber n unsigned shown) n
  | .un "!" l => return negated (← exprC forms names l)
  | .bin "&&" l r => return .both (tested (← exprC forms names l)) (tested (← exprC forms names r))
  | .bin "||" l r => return .either (tested (← exprC forms names l)) (tested (← exprC forms names r))
  | .pick _ t a b =>
    let (t, a, b) := (tested (← exprC forms names t), ← exprC forms names a, ← exprC forms names b)
    let type := commonType a.type b.type
    return .pick type t (castTo type a) (castTo type b)
  | .call f args =>
    let (f, chain) ← callOf names (fun t a => do return castTo t (← exprC forms names a)) f (rawArguments args)
    match f.answer with
    | some t => return .call t f.name chain
    | none => .error s!"the answer of {f.name}, which gives none"
  | _ =>
    if let .un mark l := raw then
      if let some t := Ty.all.find? (castMark · == mark) then return castTo t (← exprC forms names l)
    if let .bin mark (.name x) r := raw then
      if let some op := assignMark ((mark.splitOn " as a value").headD "") then
        if mark.endsWith " as a value" then
          let t ← changing names x
          let r ← exprC forms names r
          match op with
          | none => return .assign t x (castTo t r)
          | some word => match forms.bins.find? (fun (_, form) => match form with | .bin m _ _ => m == word | _ => false) with
            | some (op, _) => return .assign t x (castTo t (joined forms.wraps op (.var t x) r))
            | none => .error ""
    for (op, form) in forms.bins do
      if let some held := form.against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          return joined forms.wraps op (← exprC forms names l) (← exprC forms names r)
    for (op, form) in forms.cmps do
      if let some held := form.against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          let (l, r) := (← exprC forms names l, ← exprC forms names r)
          let type := commonType l.type r.type
          return .cmp op type (castTo type l) (castTo type r)
    for (op, form) in forms.uns do
      if let some held := form.against raw [] then
        if let some l := held.lookup "left" then return minus op (← exprC forms names l)
    .error ""
where
  /-- A minus before a number of the source is a part of the number. -/
  minus (op : Un) (l : Expr) : Expr :=
    match op, l with
    | .neg, .num t n => if t.signed && 0 ≤ n then .num t (-n) else .un .neg t l
    | .neg, l => if forms.wraps && l.type.signed then .cast l.type (.un .neg l.type.plain (castTo l.type.plain l)) else .un .neg l.type l
    | _, _ => .un op l.type l

/-- A value of Python in the type `t`, where its place can give it that type. -/
def typed (t : Ty) : Expr × Bool → Except String Expr
  | (e, loose) =>
    if e.type == t then .ok e
    else if !loose then
      .error (if e.type.places != t.places then s!"a value of {e.type.places} places where one of {t.places} belongs"
        else s!"a value of {if t.signed then "a word with no sign where a signed one" else "a signed word where one with no sign"} belongs")
    else match e with
      | .num _ n => if inRange t n then .ok (.num t n) else .error s!"{n}, which is past the values of its type"
      | _ => .ok (.cast t e)

/-- The type of a value of Python that nothing around it gives. -/
def usual (e : Expr) : Ty := match e with
  | .num _ n => naturalType n
  | _ => e.type

/-- The type of two values that nothing around them gives. -/
def jointType (a b : Ty) : Ty :=
  if a == .wide || b == .wide then .wide else if a == .long || b == .long then .long else if a == .int || b == .int then .int else .word

def usualOf (l r : Expr) : Ty := jointType (usual l) (usual r)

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

def Bin.named (word : String) : Option Bin := Bin.all.find? (·.word == word)
def Cmp.named (word : String) : Option Cmp := Cmp.all.find? (·.word == word)

/-- The operator that a link of a chain names, and 1 where the value before the link is the right side. -/
def linkOf (mark : String) : String × Bool :=
  let word := String.ofList (mark.toList.drop 1)
  if word.startsWith "r_" then (String.ofList (word.toList.drop 2), true) else (word, false)

/-- A call that Python makes in the way of its function: one that runs as a chain, or a plain one. -/
def ranAs (names : Names) (f : String) (chained : Bool) : Except String Unit :=
  if names.chains.contains f == chained then .ok ()
  else if chained then .error s!"a chain of {f}, which is none" else .error s!"a call of {f} that nothing runs"

mutual

/-- A value of Python. A comparison is no value without `int`, since Python shows it as True or False. -/
partial def exprPython (forms : Forms) (names : Names) (raw : Raw) : Made := do
  match raw with
  | .name x =>
    if names.arrays.any (·.name == x) then .error s!"{x}, an array where a value belongs"
    return (.var ((names.types.lookup x).getD .word) x, false)
  | .num n _ _ => return (.num (naturalType n) n, true)
  | .at_ x indexes =>
    let held ← arrayOf names x
    let places ← (rawArguments indexes).mapM fun i => do
      let (i, loose) ← exprPython forms names i
      if i.type.signed && !(loose && condition i) then .error s!"an index of {x} that can be less than 0, where Python counts from the end"
      if i.type.places == 64 then .error s!"an index of {x} on 64 places"
      typed .word (i, loose)
    return (.at_ held.type x (← placeIn held places), false)
  | .un "length" (.name x) =>
    if (← arrayOf names x).parameter then .error s!"the length of {x}, which C does not give to a function"
    return (.length x, false)
  | .bin ":=" (.name x) r =>
    let t ← changing names x
    return (.assign t x (← typed t (← exprPython forms names r)), false)
  | .bin "before" (.name x) r =>
    let t ← changing names x
    match ← typed t (← exprPython forms names r) with
    | .bin op u (.var _ y) (.num _ 1) =>
      if (op == .add || op == .sub) && u == t && y == x then return (.post op t x, false) else .error ""
    | _ => .error ""
  | .un "yield" (.call f args) =>
    ranAs names f true
    return ← callPython forms names f args
  | .call "chain" (.arg (.call f args) .none) =>
    ranAs names f true
    return ← callPython forms names f args
  | .un "-" (.num n _ _) =>
    if n ≤ 9223372036854775808 then return (.num (naturalType (-n)) (-n), true) else .error ""
  | .un "int" l => if truth l then return (← testPython forms names l, true)
  | .pick _ t a b =>
    let test ← testPython forms names t
    if let .ok pair := (do paired (← exprPython forms names a) (← exprPython forms names b) : Except String (Ty × Expr × Expr)) then
      return (.pick pair.1 test pair.2.1 pair.2.2, false)
  | .call f args =>
    ranAs names f false
    return ← callPython forms names f args
  | .un mark l =>
    if let some t := Ty.all.find? (className · == mark) then return (castTo t (← exprPython forms names l).1, false)
    if mark.startsWith "." then
      let (l, _) ← exprPython forms names l
      if let some t := Ty.all.find? (fun t => "." ++ linkCast t == mark) then return (castTo t l, false)
      match (linkOf mark).1 with
      | "neg" => return (.un .neg l.type l, false)
      | "not_" => return (.un .not l.type l, false)
      | "unless" => return (.unless l, false)
      | _ => .error ""
  | .bin mark l r =>
    if mark.startsWith "." then
      let (word, right) := linkOf mark
      let (first, _) ← exprPython forms names l
      match Bin.named word, Cmp.named word with
      | some op, _ =>
        if op.shifts then
          if right then .error ""
          return (.bin op first.type first (← countPython forms names first.type r), false)
        let second ← typed first.type (← exprPython forms names r)
        return (if right then .bin op first.type second first else .bin op first.type first second, false)
      | none, some op =>
        let second ← typed first.type (← exprPython forms names r)
        return (if right then .cmp op first.type second first else .cmp op first.type first second, false)
      | none, none => .error ""
  | _ => pure ()
  -- the low places of a value of another type, or of a comparison
  for t in [Ty.word, .wide] do
    if let some held := (forms.to t).against raw [] then
      if let some l := held.lookup "left" then
        if let .ok e := lowWord forms names t l then return (e, false)
        if let .ok (l, loose) := exprPython forms names l then
          if l.type != t && (!loose || condition l) then return (castTo t l, false)
          -- a number has its type with it where nothing around it gives that type
          if let .num _ n := l then
            if loose && inRange t n then return (.num t n, false)
  let mut question := ""
  for op in Bin.all do
    let mut tried : List Ty := []
    for t in Ty.all do
      if tried.contains t then continue
      -- the types with this form of the operator. Where there is more than one, the two sides give the type
      let types := forms.alike t op
      tried := types ++ tried
      let chosen := fun (usual : Ty) (loose : Bool) => if types.length == 1 || (loose && !types.contains usual) then t else usual
      if let some held := (forms.bin t op).against raw [] then
        if let (some l, some r) := (held.lookup "left", held.lookup "right") then
          if op.shifts then
            match (do
              let l ← exprPython forms names l
              let t := chosen (if l.2 then usual l.1 else l.1.type) l.2
              if !types.contains t then let _ ← typed (types.headD .word) l
              return Expr.bin op t (← typed t l) (← countPython forms names t r) : Except String Expr) with
            | .ok e => return (e, false)
            | .error q => question := q
          else match exprPython forms names l, exprPython forms names r with
          | .ok l, .ok r =>
              match (do
                if types.length == 1 then return (t, ← typed t l, ← typed t r)
                let (u, a, b) ← paired l r
                if types.contains u then return (u, a, b)
                return (t, ← typed t l, ← typed t r) : Except String (Ty × Expr × Expr)) with
              | .ok (t, l, r) => return (.bin op t l r, false)
              | .error q => question := q
          | .error q, _ | _, .error q => if question == "" then question := q
  for t in Ty.all do
    for (op, form) in forms.unsOf t do
      if let some held := form.against raw [] then
        if let some l := held.lookup "left" then
          match (do typed t (← exprPython forms names l) : Except String Expr) with
          | .ok l =>
            -- a minus before a number is a part of the number
            if let .num u n := l then
              if u.signed then return (if op == .neg && 0 ≤ n then .num u (-n) else .un op u l, false)
            return (.un op t l, false)
          | .error q => if question == "" then question := q
  for t in [Ty.int, .long] do
    if let some held := (forms.to t).against raw [] then
      if let some l := held.lookup "left" then
        if let .ok e := lowWord forms names t.plain l then return (castTo t e, false)
        let (l, _) ← exprPython forms names l
        return (castTo t l, false)
  match raw with
  | .un "int" l => exprPython forms names l
  | _ => .error question

/-- The low places of a sum, a difference, a product or a negation, for a type `t` with no sign. An int of Python has no end, and
so these places are those of the operator on two words. -/
partial def lowWord (forms : Forms) (names : Names) (t : Ty) (raw : Raw) : Except String Expr := do
  if let .un "-" l := raw then
    if let .num .. := l then .error ""
    return .un .neg t (castTo t (← exprPython forms names l).1)
  let .bin mark l r := raw | .error ""
  let some op := [("+", Bin.add), ("-", .sub), ("*", .mul)].lookup mark | .error ""
  let (l, _) ← exprPython forms names l
  let (r, _) ← exprPython forms names r
  return .bin op t (castTo t l) (castTo t r)

/-- The count of a shift of Python on a word of the type `t`. Python shifts by a count past the places of the word too, and C
gives it no value. A count thus has its check, or it is below them for every input. -/
partial def countPython (forms : Forms) (names : Names) (t : Ty) (raw : Raw) : Except String Expr := do
  let (checked, raw) := match raw with
    | .un mark count => if mark == countMark t then (true, count) else (false, raw)
    | _ => (false, raw)
  let (e, loose) ← exprPython forms names raw
  let count := match e with | .num _ n => if loose then .num (naturalType n) n else e | e => e
  if checked || below t.places count then return count
  .error s!"a shift whose count is not below {t.places} for every input"

partial def callPython (forms : Forms) (names : Names) (f : String) (args : Raw) : Made := do
  let (f, chain) ← callOf names (fun t a => do typed t (← exprPython forms names a)) f (rawArguments args)
  match f.answer with
  | some t => return (.call t f.name chain, false)
  | none => .error s!"the answer of {f.name}, which gives none"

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
  | .var _ x | .post _ _ x => [x]
  | .assign _ x e => x :: Expr.names e
  | .num .. | .none | .ref .. | .length _ => []
  | .at_ _ _ i => Expr.names i
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.names l ++ Expr.names r
  | .un _ _ l | .cast _ l | .unless l => Expr.names l
  | .pick _ t a b => Expr.names t ++ Expr.names a ++ Expr.names b
  | .call _ _ args => Expr.names args

/-- Each variable that an expression changes. -/
def Expr.changed : Expr → List String
  | .assign _ x e => x :: Expr.changed e
  | .post _ _ x => [x]
  | .var .. | .num .. | .none | .ref .. | .length _ => []
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.changed l ++ Expr.changed r
  | .un _ _ l | .cast _ l | .unless l | .at_ _ _ l | .call _ _ l => Expr.changed l
  | .pick _ t a b => Expr.changed t ++ Expr.changed a ++ Expr.changed b

/-- Each variable that one side of an operator changes and the other side reads or changes too. C fixes no order of the two,
and it gives the expression no value (C11 6.5 paragraph 2). -/
def Expr.clashes : Expr → List String
  | .bin _ _ l r | .cmp _ _ l r | .arg l r =>
    (Expr.changed l).filter (Expr.names r).contains ++ (Expr.changed r).filter (Expr.names l).contains ++ Expr.clashes l ++ Expr.clashes r
  | .assign _ x e => (if (Expr.changed e).contains x then [x] else []) ++ Expr.clashes e
  | .both l r | .either l r => Expr.clashes l ++ Expr.clashes r
  | .un _ _ l | .cast _ l | .unless l | .at_ _ _ l | .call _ _ l => Expr.clashes l
  | .pick _ t a b => Expr.clashes t ++ Expr.clashes a ++ Expr.clashes b
  | .var .. | .num .. | .none | .ref .. | .post .. | .length _ => []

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
  | .note _ remark => remark.text

/-- The words that no variable has, since one of the languages uses each of them. -/
def reserved : List String :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float",
   "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
   "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "and", "as", "assert",
   "async", "await", "class", "def", "del", "elif", "except", "finally", "from", "global", "import", "in", "is",
   "lambda", "nonlocal", "not", "or", "pass", "raise", "try", "with", "yield", "match", "type", "print", "printf",
   "fputs", "puts", "fprintf", "putchar", "main", "stdin", "stdout", "stderr", "uint32_t", "int32_t", "uint64_t", "asm", "typeof",
   "unix", "linux", "range", "None", "True", "False", "EOF", "NULL", "BUFSIZ",
   "ctypes", "math", "abs", "exit", "abort", "int64_t", "sys", "os", "typing", "memset", "chain", "U32", "I32", "U64", "I64", "fractions", "calloc"]

/-- The names that Python gives a value before a program starts. In the main program, a read of one that has no value from
the program does not stop. -/
def given_ : List String :=
  ["aiter", "all", "anext", "any", "ascii", "bin", "bool", "breakpoint", "bytearray", "bytes", "callable", "chr",
   "classmethod", "compile", "complex", "copyright", "credits", "delattr", "dict", "dir", "divmod", "enumerate", "eval",
   "exec", "filter", "format", "frozenset", "getattr", "globals", "hasattr", "hash", "help", "hex", "id", "input",
   "isinstance", "issubclass", "iter", "len", "license", "list", "locals", "map", "max", "memoryview", "min", "next",
   "object", "oct", "open", "ord", "property", "quit", "repr", "reversed", "round", "set", "setattr", "slice", "sorted",
   "staticmethod", "str", "sum", "super", "tuple", "vars", "zip", "Ellipsis", "NotImplemented", "StopIteration",
   "StopAsyncIteration", "KeyboardInterrupt", "SystemExit", "GeneratorExit", "BaseExceptionGroup", "ExceptionGroup"]

def isGiven (word : String) : Bool :=
  given_.contains word || word.endsWith "Error" || word.endsWith "Exception" || word.endsWith "Warning"

/-- The functions of the library of C, and those that gcc knows with no header. C11 7.1.3 reserves each name of the library, and
a program that defines one has no value there. A compiler can take its own function in the place of that one. -/
def library : List String :=
  ["remove", "rename", "tmpfile", "tmpnam", "fclose", "fflush", "fopen", "freopen", "setbuf", "setvbuf", "fscanf",
   "scanf", "snprintf", "sprintf", "sscanf", "vprintf", "fgetc", "fgets", "fputc", "getc", "getchar", "gets", "putc",
   "ungetc", "fread", "fwrite", "fgetpos", "fseek", "fsetpos", "ftell", "rewind", "clearerr", "feof", "ferror",
   "perror", "getline", "malloc", "calloc", "realloc", "free", "rand", "srand", "atoi", "labs", "div", "pow", "sqrt",
   "exp", "log", "sin", "cos", "tan", "floor", "ceil", "round", "fabs", "index", "signal", "raise", "strlen", "memcpy",
   "memset", "memcmp", "strcmp", "gamma", "y0", "y1", "yn", "j0", "j1", "jn", "ffs", "cabs", "cacos", "cacosh", "carg",
   "casin", "casinh", "catan", "catanh", "ccos", "ccosh", "cexp", "cimag", "clog", "conj", "cpow", "cproj", "creal",
   "csin", "csinh", "csqrt", "ctan", "ctanh", "isalnum", "isalpha", "isblank", "iscntrl", "isdigit", "isgraph",
   "islower", "isprint", "ispunct", "isspace", "isupper", "isxdigit", "tolower", "toupper", "feclearexcept", "fegetenv",
   "fegetexceptflag", "fegetround", "feholdexcept", "feraiseexcept", "fesetenv", "fesetexceptflag", "fesetround",
   "fetestexcept", "feupdateenv", "imaxabs", "imaxdiv", "strtoimax", "strtoumax", "wcstoimax", "wcstoumax",
   "localeconv", "setlocale", "longjmp", "fprintf", "fputs", "printf", "putchar", "puts", "vfprintf", "vfscanf",
   "vscanf", "vsnprintf", "vsprintf", "vsscanf", "abort", "abs", "aligned_alloc", "at_quick_exit", "atexit", "atof",
   "atol", "atoll", "bsearch", "exit", "getenv", "ldiv", "llabs", "lldiv", "mblen", "mbstowcs", "mbtowc", "qsort",
   "quick_exit", "strtod", "strtof", "strtol", "strtold", "strtoll", "strtoul", "strtoull", "system", "wcstombs",
   "wctomb", "memchr", "memmove", "strcat", "strchr", "strcoll", "strcpy", "strcspn", "strerror", "strncat", "strncmp",
   "strncpy", "strpbrk", "strrchr", "strspn", "strstr", "strtok", "strxfrm", "call_once", "cnd_broadcast",
   "cnd_destroy", "cnd_init", "cnd_signal", "cnd_timedwait", "cnd_wait", "mtx_destroy", "mtx_init", "mtx_lock",
   "mtx_timedlock", "mtx_trylock", "mtx_unlock", "thrd_create", "thrd_current", "thrd_detach", "thrd_equal",
   "thrd_exit", "thrd_join", "thrd_sleep", "thrd_yield", "tss_create", "tss_delete", "tss_get", "tss_set", "asctime",
   "clock", "ctime", "difftime", "gmtime", "localtime", "mktime", "strftime", "time", "timespec_get", "c16rtomb",
   "c32rtomb", "mbrtoc16", "mbrtoc32", "btowc", "fgetwc", "fgetws", "fputwc", "fputws", "fwide", "fwprintf", "fwscanf",
   "getwc", "getwchar", "mbrlen", "mbrtowc", "mbsinit", "mbsrtowcs", "putwc", "putwchar", "swprintf", "swscanf",
   "ungetwc", "vfwprintf", "vfwscanf", "vswprintf", "vswscanf", "vwprintf", "vwscanf", "wcrtomb", "wcscat", "wcschr",
   "wcscmp", "wcscoll", "wcscpy", "wcscspn", "wcsftime", "wcslen", "wcsncat", "wcsncmp", "wcsncpy", "wcspbrk",
   "wcsrchr", "wcsrtombs", "wcsspn", "wcsstr", "wcstod", "wcstof", "wcstok", "wcstol", "wcstold", "wcstoll", "wcstoul",
   "wcstoull", "wcsxfrm", "wctob", "wmemchr", "wmemcmp", "wmemcpy", "wmemmove", "wmemset", "wprintf", "wscanf",
   "iswalnum", "iswalpha", "iswblank", "iswcntrl", "iswctype", "iswdigit", "iswgraph", "iswlower", "iswprint",
   "iswpunct", "iswspace", "iswupper", "iswxdigit", "towctrans", "towlower", "towupper", "wctrans", "wctype", "acos",
   "asin", "atan", "atan2", "acosh", "asinh", "atanh", "cosh", "sinh", "tanh", "exp2", "expm1", "frexp", "ilogb",
   "ldexp", "log10", "log1p", "log2", "logb", "modf", "scalbn", "scalbln", "cbrt", "hypot", "erf", "erfc", "lgamma",
   "tgamma", "nearbyint", "rint", "lrint", "llrint", "lround", "llround", "trunc", "fmod", "remainder", "remquo",
   "copysign", "nan", "nextafter", "nexttoward", "fdim", "fmax", "fmin", "fma"]

/-- 1 where the library of C has the name. A function of its mathematics has a form for each of two other types, with `f` or
`l` after its name. -/
def inLibrary (word : String) : Bool :=
  library.contains word || ((word.endsWith "f" || word.endsWith "l") && mathematics.contains (String.ofList word.toList.dropLast))
where
  mathematics : List String :=
    ["acos", "asin", "atan", "atan2", "cos", "sin", "tan", "acosh", "asinh", "atanh", "cosh", "sinh", "tanh", "exp",
     "exp2", "expm1", "frexp", "ilogb", "ldexp", "log", "log10", "log1p", "log2", "logb", "modf", "scalbn", "scalbln",
     "cbrt", "fabs", "hypot", "pow", "sqrt", "erf", "erfc", "lgamma", "tgamma", "ceil", "floor", "nearbyint", "rint",
     "lrint", "llrint", "round", "lround", "llround", "trunc", "fmod", "remainder", "remquo", "copysign", "nan",
     "nextafter", "nexttoward", "fdim", "fmax", "fmin", "fma"]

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
first. `step` holds what a turn of a `for` ends with, and it is none outside a loop. `stale` holds each one that C
declares again with no value, where Python keeps the last value.

`marked` is 0 for a source of Python that does not say that it holds the steps of C. `notes` holds each line of a comment
that has no place yet. `bound` holds each variable of one block alone, and `consts` each name that takes no second value.
`marks` holds the words of each declaration. `statics` makes the variables outside the functions, and `shared` holds their
names. `foreign` holds those that a function of Python does not name in a `global`. -/
structure State where
  rest : List Placed := []
  known : List (String × Ty) := []
  sure : List String := []
  seen : List String := []
  lifted : List (String × Ty × List String) := []
  holes : List Hole := []
  functions : List Function := []
  answer : Option Ty := none
  inside : Bool := false
  step : Option Program := none
  arrays : List Array_ := []
  stale : List String := []
  marked : Bool := true
  notes : List Note := []
  bound : List String := []
  consts : List String := []
  statics : Program := .done
  shared : List String := []
  foreign : List String := []
  marks : List (String × List String) := []
  chains : List String := []
  deriving Inhabited

/-- The names in scope, for an expression. -/
def State.names (s : State) : Names :=
  ⟨s.known, s.functions, s.arrays.filter (fun a => s.seen.contains a.name), s.chains, s.consts, s.foreign⟩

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

/-- The mark of a statement that the author writes in the form of the key `key` of a flavor. -/
def flavorMark (key : String) : String := "flavor " ++ key

/-- The defect that `placed` starts with, as the form that takes its place, with the mark of its key where it has one. -/
def mended (language : Language) (syntax_ : Syntax_) (placed : List Placed) : Option (List Placed × List String) :=
  let place := placeOf placed
  let types := Ty.all.map (typeWord language)
  language.dirty.findSome? fun d =>
    if d.form == "" || types.contains d.symbol then none
    else (startsAs syntax_ (bare (tokensOf syntax_.block d.defect)) placed {}).bind fun (gaps, after) =>
      if gaps.text.any (fun (c : Char) => d.refuses.contains c) then none
      else
        -- an expression that takes the place of a gap keeps its parentheses
        let kept : List (String × Raw) := gaps.raws.map fun held => (held.1, Raw.name ("(" ++ held.2.shown ++ ")"))
        let form := fillForm d.form { gaps with raws := kept }
        some ((tokensOf syntax_.block form).map (fun p => { p with place := place }) ++ after, ((keyOf language d.defect).map flavorMark).toList)

/-- What a Python source says whose stops are the steps that C gives no value. -/
def markSaid : String := "C11 gives some steps no value, and this program stops at each of them."

def markText : String := "\"\"\"" ++ markSaid ++ "\"\"\"\n"

/-- Each step of an expression that can stop Python. C has no stop there, and it can go on with any value. -/
def Expr.stopping (arrays : List Array_) : Expr → List String
  | .var .. | .num .. | .none | .ref .. | .length _ => []
  | .bin op t l r =>
    let divides := op == .div || op == .rem
    -- a word that takes a constant with `|` is not 0
    let zero : Bool := match r with
      | .num _ n => n == 0 || (n == -1 && t.signed)
      | .bin .bitor u _ (.num _ n) | .bin .bitor u (.num _ n) _ => u.signed || n == 0
      | _ => true
    let own := if divides then (if zero then ["a quotient that can have no value"] else [])
      else if op.shifts && !below t.places r then [s!"a count that can be past {t.places - 1}"]
      else if t.signed && [Bin.add, .sub, .mul, .shl].contains op then ["a signed result that can be past its type"] else []
    own ++ Expr.stopping arrays l ++ Expr.stopping arrays r
  | .assign _ _ e => Expr.stopping arrays e
  | .post _ t _ => if t.signed then ["a signed result that can be past its type"] else []
  | .un op t l => (if op == .neg && t.signed then ["a signed result that can be past its type"] else []) ++ Expr.stopping arrays l
  | .at_ _ x is =>
    let sizes := ((arrays.find? (·.name == x)).map (·.sizes)).getD []
    let within := (argumentsOf is).length == sizes.length && ((argumentsOf is).zip sizes).all fun (i, size) =>
      match i, size with | .num _ n, some size => 0 ≤ n && n < size | _, _ => false
    (if within then [] else [s!"an index of {x} that can be past its size"]) ++ Expr.stopping arrays is
  | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.stopping arrays l ++ Expr.stopping arrays r
  | .cast _ l | .unless l | .call _ _ l => Expr.stopping arrays l
  | .pick _ t a b => Expr.stopping arrays t ++ Expr.stopping arrays a ++ Expr.stopping arrays b

/-- 1 where C can hold the expression of a source, and else a question for each stop of Python in it. -/
def going (block : Bool) (place : Nat) (e : Expr) : Read Bool := do
  let state ← get
  if !block || state.marked then return true
  let found := (Expr.stopping state.names.arrays e).eraseDups
  for one in found do askAt place s!"{one}, where Python stops and C does not"
  return found.isEmpty

/-- The comments as statements. -/
def noted (notes : List Note) : Program := notes.foldr (fun n rest => .note (!n.own) n.remark rest) .done

/-- The comment before the code that starts at the line `place`. -/
def notesBefore (place : Nat) : Read Program := do
  let (first, rest) := (← get).notes.span fun n => n.line < place || (n.line == place && n.own)
  modify ({ · with notes := rest })
  return noted first

/-- The comment that ends the line of the statement that the reader took last. -/
def notesBeside : Read Program := do
  let next := (← get).rest.head?.map (·.place)
  let (first, rest) := (← get).notes.span fun n => !n.own && (next.map fun line => decide (n.line < line)).getD true
  modify ({ · with notes := rest })
  return noted first

/-- A statement of C with the comment before it and the one that ends its line. A block takes no comment after it. -/
def withNotes (body : Read Program) : Read Program := do
  let start := (← get).rest.head?
  let before ← notesBefore ((start.map (·.place)).getD 0)
  let made ← body
  if (start.map (·.token)) == some (.mark "{") then return before.append made
  let after ← notesBeside
  let after := match made, after with
    | .done, .note _ t rest => .note false t rest
    | _, after => after
  return before.append (made.append after)

/-- The first statement of a program, and the program after it. -/
def Program.split : Program → Option (Program × Program)
  | .done => none
  | .set t x e rest => some (.set t x e .done, rest)
  | .bind t x e rest => some (.bind t x e .done, rest)
  | .declare t x rest => some (.declare t x .done, rest)
  | .update op x e rest => some (.update op x e .done, rest)
  | .out e rest => some (.out e .done, rest)
  | .text t rest => some (.text t .done, rest)
  | .act f args rest => some (.act f args .done, rest)
  | .branch t yes no rest => some (.branch t yes no .done, rest)
  | .loop t body rest => some (.loop t body .done, rest)
  | .for_ first t step body rest => some (.for_ first t step body .done, rest)
  | .ret e rest => some (.ret e .done, rest)
  | .leave rest => some (.leave .done, rest)
  | .stop rest => some (.stop .done, rest)
  | .next rest => some (.next .done, rest)
  | .array t x sizes first rest => some (.array t x sizes first .done, rest)
  | .store t x is e rest => some (.store t x is e .done, rest)
  | .clear t x b rest => some (.clear t x b .done, rest)
  | .quit e rest => some (.quit e .done, rest)
  | .abort rest => some (.abort .done, rest)
  | .marks ws rest => (Program.split rest).map fun (first, rest) => (.marks ws first, rest)
  | .note b n rest => some (.note b n .done, rest)

/-- Each statement of a program. -/
partial def singles (p : Program) : List Program := match Program.split p with | some (first, rest) => first :: singles rest | none => []

/-- The body of a loop with its step before each `next`, as Python writes it. A `next` of a loop inside is not one of these. -/
partial def withStep (step : Program) (p : Program) : Program :=
  match p with
  | .next rest => step.append (.next (withStep step rest))
  | .branch t yes no rest => .branch t (withStep step yes) (withStep step no) (withStep step rest)
  | p => match Program.split p with | some (first, rest) => first.append (withStep step rest) | none => .done

/-- The body with no step before each `next`. None where a `next` has none. -/
partial def withoutStep (step : Program) (p : Program) : Option Program :=
  match after step p with
  | some (.next rest) => (withoutStep step rest).map .next
  | _ => match p with
    | .next _ => none
    | .branch t yes no rest => do return .branch t (← withoutStep step yes) (← withoutStep step no) (← withoutStep step rest)
    | p => match Program.split p with | some (first, rest) => (withoutStep step rest).map first.append | none => some .done
where
  after (start p : Program) : Option Program :=
    match Program.split start, Program.split p with
    | none, _ => some p
    | some (one, more), some (other, rest) => if one == other then after more rest else none
    | some _, none => none

/-- Each variable that a program gives a value or takes one from. -/
partial def Program.changes (p : Program) : List String :=
  match p with
  | .set _ x e rest | .bind _ x e rest | .update _ x e rest => x :: Expr.changed e ++ Program.changes rest
  | .declare _ x rest => x :: Program.changes rest
  | .out e rest | .act _ e rest | .ret e rest | .quit e rest => Expr.changed e ++ Program.changes rest
  | .array _ _ sizes first rest => Expr.changed sizes ++ Expr.changed first ++ Program.changes rest
  | .store _ _ is e rest => Expr.changed is ++ Expr.changed e ++ Program.changes rest
  | .branch t yes no rest => Expr.changed t ++ Program.changes yes ++ Program.changes no ++ Program.changes rest
  | .loop t body rest => Expr.changed t ++ Program.changes body ++ Program.changes rest
  | .for_ first t step body rest => Program.changes first ++ Expr.changed t ++ Program.changes step ++ Program.changes body ++ Program.changes rest
  | p => match Program.split p with | some (_, rest) => Program.changes rest | none => []

/-- The statement that adds 1 to a variable. -/
def oneMore (t : Ty) (x : String) : Program :=
  if t == .word then .update .add x (.num .word 1) .done else .set t x (.bin .add t (.var t x) (.num t 1)) .done

def Expr.calls : Expr → List String
  | .call _ f args => f :: Expr.calls args
  | .assign _ _ e => Expr.calls e
  | .post .. => []
  | .var .. | .num .. | .none | .ref .. | .length _ => []
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.calls l ++ Expr.calls r
  | .un _ _ l | .cast _ l | .unless l | .at_ _ _ l => Expr.calls l
  | .pick _ t a b => Expr.calls t ++ Expr.calls a ++ Expr.calls b

/-- The parts of a program that run in an order: each expression, and each function that a statement calls. The parts of
one statement whose order C does not give are the two sides of an `arg`. -/
def Program.parts : Program → List (Option String × Expr)
  | .done => []
  | .set _ _ e rest | .bind _ _ e rest | .out e rest | .ret e rest | .quit e rest => (none, e) :: Program.parts rest
  | .update _ x e rest => (none, .arg (.var .word x) (.arg e .none)) :: Program.parts rest
  | .act f args rest => (some f, args) :: Program.parts rest
  | .store _ _ i e rest => (none, .arg i (.arg e .none)) :: Program.parts rest
  | .array _ _ n first rest => (none, .arg n first) :: Program.parts rest
  | .branch t yes no rest => (none, t) :: (Program.parts yes ++ Program.parts no ++ Program.parts rest)
  | .loop t body rest => (none, t) :: (Program.parts body ++ Program.parts rest)
  | .for_ first t step body rest => Program.parts first ++ (none, t) :: (Program.parts step ++ Program.parts body ++ Program.parts rest)
  | .text _ rest | .leave rest | .stop rest | .next rest | .clear _ _ _ rest | .abort rest | .declare _ _ rest
  | .marks _ rest | .note _ _ rest => Program.parts rest

/-- The functions that a program calls. -/
def Program.calls (p : Program) : List String := (Program.parts p).flatMap fun (f, e) => f.toList ++ Expr.calls e

/-- 1 where the end of a range is the same in each turn. No call and no element is then in it, and the body changes none of
its variables. A call in the body can change those of `shared`, which the functions share. -/
def steady (shared : List String) (x : String) (last : Expr) (body : Program) : Bool :=
  let rec plain_ : Expr → Bool
    | .call .. | .at_ .. | .ref .. | .assign .. | .post .. => false
    | .var .. | .num .. | .none | .length _ => true
    | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => plain_ l && plain_ r
    | .un _ _ l | .cast _ l | .unless l => plain_ l
    | .pick _ t a b => plain_ t && plain_ a && plain_ b
  let changed := Program.changes body
  plain_ last && !((Expr.names last).any shared.contains && !(Program.calls body).isEmpty) && !changed.contains x && !(Expr.names last).any fun y => y == x || changed.contains y

/-- The type, the variable, the start and the end of a loop that the `for` of Python runs in the same way. Python reads the
end of a range once, it gives the variable its next value itself, and it leaves the last one in it. The body then changes
neither, and the variable belongs to the loop, so that nothing reads it after. The step adds 1 below the end, and so it
always fits. -/
def rangeOf (shared : List String) (first : Program) (t : Expr) (step body : Program) : Option (Ty × String × Expr × Expr) :=
  match first, t with
  | .bind t x start .done, .cmp .lt u (.var _ y) last =>
    if t == u && x == y && step == oneMore t x && steady shared x last body then some (t, x, start, last) else none
  | _, _ => none

/-- The program with a comment at the end of a line only where its statement has a line. A simple statement has one, and so
does the head of a block. `line` is 1 where one is there. -/
def settled (line : Bool) : Program → Program
  | .done => .done
  | .note b t rest => .note (b && line) t (settled false rest)
  | .marks ws rest => .marks ws (settled line rest)
  | .branch t yes no rest => .branch t (settled true yes) (settled true no) (settled false rest)
  | .loop t body rest => .loop t (settled true body) (settled false rest)
  | .for_ first t step body rest => .for_ first t step (settled true body) (settled false rest)
  | .set t x e rest => .set t x e (settled true rest)
  | .bind t x e rest => .bind t x e (settled true rest)
  | .declare t x rest => .declare t x (settled true rest)
  | .update op x e rest => .update op x e (settled true rest)
  | .out e rest => .out e (settled true rest)
  | .text t rest => .text t (settled true rest)
  | .act f args rest => .act f args (settled true rest)
  | .ret e rest => .ret e (settled true rest)
  | .leave rest => .leave (settled true rest)
  | .stop rest => .stop (settled true rest)
  | .next rest => .next (settled true rest)
  | .array t x sizes first rest => .array t x sizes first (settled true rest)
  | .store t x is e rest => .store t x is e (settled true rest)
  | .clear t x b rest => .clear t x b (settled true rest)
  | .quit e rest => .quit e (settled true rest)
  | .abort rest => .abort (settled true rest)

/-- 1 where the name can take a value, and else a question: C gives a `const` one value alone. -/
def taking (place : Nat) (x : String) : Read Bool := do
  if (← get).consts.contains x then
    askAt place s!"a second value of {x}, which is const"
    return false
  if (← get).foreign.contains x then
    askAt place s!"{x}, which is another variable in a function of Python with no global"
    return false
  return true

/-- 1 where the reader can take each name, and else a question for each other one. A read of a variable with no value is a
part of the program, and it stops the run in each language. Two reads do not stop Python, and they are questions. One is of
a variable that C declares again with no value. The other is of a name that Python gives a value itself. -/
def valued (block : Bool) (place : Nat) (names : List String) : Read Bool := do
  let state ← get
  let mut whole := true
  for x in names.eraseDups do
    if !(if block then (state.known.lookup x).isSome && (!state.bound.contains x || state.seen.contains x) else state.seen.contains x) then
      askAt place (if block then s!"{x}, which has no value on a line before it" else s!"{x}, which no declaration in scope gives")
      whole := false
    else if !state.sure.contains x && ((block && !state.marked) || state.stale.contains x || (!state.inside && isGiven x)) then
      askAt place s!"{x}, which has no value on each path to here"
      whole := false
  return whole

/-- `x` made a variable of the function, with a value or with none. In a block, the program declares it before the block. -/
def give (nested : Bool) (x : String) (t : Ty) (value : Bool := true) (marks : List String := []) : Read Unit := modify fun s =>
  -- a variable of a loop or of a block is a new one after the end of its scope
  let old := (s.known.lookup x).isSome && (!s.bound.contains x || s.seen.contains x)
  { s with
    lifted := if nested && !old then s.lifted ++ [(x, t, marks)] else s.lifted
    known := if old then s.known else (x, t) :: s.known
    marks := if old then s.marks else (x, marks) :: s.marks
    bound := if old then s.bound else s.bound.filter (· != x)
    consts := if old then s.consts else s.consts.filter (· != x)
    sure := if !value then s.sure.filter (· != x) else if s.sure.contains x then s.sure else x :: s.sure
    seen := if s.seen.contains x then s.seen else x :: s.seen }

/-- The expression of `raw`, and 1 where its place gives its type. None where it is a question. -/
def valueOf (forms : Forms) (place : Nat) (raw : Raw) : Read (Option (Expr × Bool)) := do
  let state ← get
  let names := state.names
  let made : Made := if forms.syntax_.block then exprPython forms names raw else (exprC forms names raw).map (·, false)
  match made with
  | .ok (e, loose) =>
    if (← valued forms.syntax_.block place (Expr.names e)) && (← going forms.syntax_.block place e) then return some (e, loose) else return none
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
  match testPython forms state.names raw with
  | .ok e => if (← valued true place (Expr.names e)) && (← going true place e) then return some e else return none
  | .error "" => return none
  | .error question => askAt place question; return none

/-- The program that gives `x` the value `e`. -/
def assigned (nested : Bool) (place : Nat) (x : String) (t : Ty) (e : Expr) : Read (Option Program) := do
  if !fair x then
    askAt place s!"{x}, which is no name of a variable in each language"
    return none
  give nested x t
  return some (.set t x e .done)

/-- The program with the words of its declaration before it. -/
def underMarks (marks : List String) (program : Program) : Program := if marks.isEmpty then program else .marks marks program

/-- A `const` with its value. It belongs to its own block, as in C. -/
def boundTo (place : Nat) (x : String) (t : Ty) (marks : List String) (e : Expr) : Read (Option Program) := do
  if !fair x || (← get).seen.contains x then
    askAt place s!"{x}, which is no name of a new const here"
    return none
  modify fun s => { s with
    bound := if (s.known.lookup x).isSome then s.bound else x :: s.bound
    known := if (s.known.lookup x).isSome then s.known else (x, t) :: s.known
    sure := x :: s.sure.filter (· != x), seen := x :: s.seen, consts := x :: s.consts.filter (· != x) }
  return some (.marks marks (.bind t x e .done))

/-- A variable that belongs to a loop or to a block, with its first value. -/
def ownTo (place : Nat) (x : String) (t : Ty) (e : Expr) : Read (Option Program) := do
  let state ← get
  if !fair x then
    askAt place s!"{x}, which is no name of a variable in each language"
    return none
  if state.seen.contains x then
    askAt place s!"a second {x} where the first is in scope"
    return none
  if ((state.known.lookup x).getD t) != t || state.arrays.any (·.name == x) then
    askAt place s!"a second {x} of another type"
    return none
  modify fun s => { s with
    bound := if (s.known.lookup x).isSome then s.bound else x :: s.bound
    known := if (s.known.lookup x).isSome then s.known else (x, t) :: s.known
    sure := x :: s.sure.filter (· != x), seen := x :: s.seen, consts := s.consts.filter (· != x) }
  return some (.bind t x e .done)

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
    for t in Ty.all do
      if let some (gaps, after) := starts (language.layout.shows t) then
        let raw := (gaps.raws.lookup "right").getD default
        let some (e, _) ← valueOf forms place raw | return none
        -- C gives no value to an output whose form has other places (C11 7.21.6.1 p9)
        if t.places != e.type.places then
          askAt place s!"a value of {e.type.places} places where the text has a form for {t.places}"
          return none
        return some (.out (castTo t e) .done, after)
  for (op, form) in forms.updates do
    if let some (gaps, after) := starts form then
      if let (some x, some raw) := (gaps.names.lookup "left", gaps.raws.lookup "right") then
        let state ← get
        if !(← valued block place [x]) || !(← taking place x) then return none
        let type := (state.known.lookup x).getD .word
        if !block then
          let some (e, _) ← valueOf forms place raw | return none
          return some (updated forms.wraps op type x e, after)
        -- an operator of Python with one form for more than one type has it for each of them
        if type != .word && !(forms.alike .word op).contains type then
          askAt place s!"{x}, {if type.signed then "a signed word" else "a word of 64 places"} under an operator on words with no sign"
          return none
        let e ← if !op.shifts then valueAs forms place type raw
          else match countPython forms state.names type raw with
            | .ok e => if (← valued true place (Expr.names e)) && (← going true place e) then pure (some e) else pure none
            | .error question => if question != "" then askAt place question
                                 pure none
        let some e := e | return none
        if !(← going true place (.bin op type (.var type x) e)) then return none
        if type == .word then return some (.update op x e .done, after)
        return some (.set type x (.bin op type (.var type x) e) .done, after)
  return none

/-- The value `value` in each element of an array with `depth` sizes, as Python writes it. No name in it but `row` is the
program's, since a program can have a variable `len`. -/
def fillText (x value : String) : Nat → String
  | 0 => value
  | 1 => s!"({value},) * {x}._length_"
  | depth + 1 => s!"*[({fillText "row" value depth}{if depth == 1 then "" else ","}) for row in {x}],"

/-- The statement that gives each element of `x` one value. -/
def fillLine (x : String) (value : Int) (depth : Nat) : String :=
  let whole := fillText x (toString value) depth
  s!"{x}[:] = " ++ (if depth == 1 then whole else "(" ++ whole ++ ")")

/-- The byte that a fill of an array gives each byte of it, where the line is one. -/
def filledWith (held : Array_) (placed : List Placed) : Option (Nat × List Placed) :=
  (List.range 256).findSome? fun byte =>
    (past (bare (tokensOf true (fillLine held.name (spread held.type byte) held.sizes.length))) placed).map (byte, ·)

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
    if !state.inside then
      -- the main program of C ends the run with its answer
      if forms.syntax_.block then return none
      match expression forms.syntax_ rest with
      | some (raw, rest) => match ends rest with
        | some after => return (← valueAs forms place .int raw).map (.quit · .done, after)
        | none => return none
      | none => return none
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
  | ⟨.name "sys", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "exit", _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    if !forms.syntax_.block then return none
    match arguments forms.syntax_ rest with
    | some (.arg raw .none, rest) => match ends rest with
      | some after => return (← valueAs forms place .int raw).map (.quit · .done, after)
      | none => return none
    | _ => return none
  | ⟨.name "os", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "abort", _⟩ :: ⟨.mark "(", _⟩ :: ⟨.mark ")", _⟩ :: rest =>
    if !forms.syntax_.block then return none
    return (ends rest).map (.abort .done, ·)
  | ⟨.name "ctypes", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "memset", _⟩ :: ⟨.mark "(", _⟩ :: ⟨.name x, _⟩ :: ⟨.mark ",", _⟩ :: ⟨.num n, _⟩ ::
      ⟨.mark ",", _⟩ :: ⟨.name "ctypes", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "sizeof", _⟩ :: ⟨.mark "(", _⟩ :: ⟨.name y, _⟩ :: ⟨.mark ")", _⟩ ::
      ⟨.mark ")", _⟩ :: rest =>
    if !forms.syntax_.block || x != y then return none
    return (cleared state x (numberOf true n)).bind fun made => (ends rest).map (made, ·)
  | _ =>
    let some (raw, rest) := expression forms.syntax_ placed | return none
    let some after := ends rest | return none
    let block := forms.syntax_.block
    let names := state.names
    match raw with
    | .call "exit" (.arg raw .none) =>
      if block then return none
      return (← valueAs forms place .int raw).map (.quit · .done, after)
    | .call "abort" .none => if block then return none else return some (.abort .done, after)
    | .call "memset" (.arg (.name x) (.arg value (.arg (.call "sizeof" (.arg (.name y) .none)) .none))) =>
      if block || x != y then return none
      return (cleared state x (some value)).map (·, after)
    | _ =>
      let (call, chained) := match raw with
        | .un "yield" call => (call, true)
        | .call "chain" (.arg (.call f args) .none) => if block then (.call f args, true) else (raw, false)
        | _ => (raw, false)
      match call with
      | .call f args =>
        let made : Except String (Function × Expr) := do
          if block then ranAs names f chained
          callOf names (fun t a => do
            if block then typed t (← exprPython forms names a) else return castTo t (← exprC forms names a)) f (rawArguments args)
        match made with
        | .ok (function, chain) =>
          if (← valued block place (Expr.names chain)) && (← going block place chain) then return some (.act function.name chain .done, after) else return none
        | .error question => if question != "" then askAt place question
                             return none
      | _ => return none
where
  /-- The statement that gives each byte of an array one value. A parameter does not carry the size of its array. -/
  cleared (state : State) (x : String) (value : Option Raw) : Option Program :=
    if state.consts.contains x then none else match state.names.arrays.find? (·.name == x), value with
    | some held, some (.num n _ _) => if held.parameter || held.unset then none else some (.clear held.type x (n % 256) .done)
    | some held, some (.un "-" (.num n _ _)) => if held.parameter || held.unset then none else some (.clear held.type x ((256 - n % 256) % 256) .done)
    | _, _ => none

/-- 1 where no path reaches the end of the program. -/
def Program.ends : Program → Bool
  | .ret .. | .leave _ | .stop _ | .next _ | .quit .. | .abort _ => true
  | .done => false
  | .branch .none yes _ rest => Program.ends yes || Program.ends rest
  | .branch _ yes no rest => (Program.ends yes && Program.ends no) || Program.ends rest
  | .loop (.cmp .ne _ (.num _ n) (.num _ 0)) body rest => (n != 0 && !stops body) || Program.ends rest
  | .loop _ _ rest => Program.ends rest
  | .for_ _ .none _ body rest => !stops body || Program.ends rest
  | .for_ _ (.cmp .ne _ (.num _ n) (.num _ 0)) _ body rest => (n != 0 && !stops body) || Program.ends rest
  | .for_ _ _ _ _ rest => Program.ends rest
  | .set _ _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest | .array _ _ _ _ rest | .store _ _ _ _ rest
  | .clear _ _ _ rest | .declare _ _ rest | .bind _ _ _ rest | .marks _ rest | .note _ _ rest => Program.ends rest
where
  /-- 1 where the program can end the loop that holds it. -/
  stops : Program → Bool
    | .stop _ => true
    | .branch _ yes no rest => stops yes || stops no || stops rest
    | .done | .ret .. | .leave _ | .next _ | .quit .. | .abort _ => false
    | .loop _ _ rest | .for_ _ _ _ _ rest | .set _ _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest | .array _ _ _ _ rest
    | .store _ _ _ _ rest | .clear _ _ _ rest | .declare _ _ rest | .bind _ _ _ rest | .marks _ rest | .note _ _ rest => stops rest

/-- The program of a part, with a declaration before it of each variable that its blocks declare first. -/
def raised (nested : Bool) (part : Program) : Read Program := do
  let state ← get
  if nested || state.lifted.isEmpty then return part
  set { state with lifted := [] }
  return state.lifted.foldr (fun (x, t, marks) rest => underMarks marks (.declare t x rest)) part

/-- A block read in a scope of its own. Its variables keep their place in the program. -/
def inScope {α : Type} (body : Read α) : Read α := do
  let before ← get
  let made ← body
  modify fun s => { s with seen := before.seen, consts := before.consts }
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

/-- The bridge words before a type of C, each one of `words`, and what follows them. -/
def marksAt (said : List (String × String)) (words : List String) : List Placed → List String × List Placed
  | ⟨.name word, at_⟩ :: rest =>
    match (bridgeOf said word).filter words.contains with
    | some mark => let (more, after) := marksAt said words rest; (mark :: more, after)
    | none => ([], ⟨.name word, at_⟩ :: rest)
  | rest => ([], rest)

/-- The first values of an array: a value, or a group of them. -/
inductive First
  | value (raw : Raw)
  | group (parts : List First)
  deriving Inhabited

/-- The first values between two braces. -/
partial def firstValues (syntax_ : Syntax_) (source : List Placed) : Option (List First × List Placed) :=
  match source with
  | ⟨.mark "}", _⟩ :: after => some ([], after)
  | _ =>
    let one : Option (First × List Placed) := match source with
      | ⟨.mark "{", _⟩ :: rest => (firstValues syntax_ rest).map fun (parts, after) => (First.group parts, after)
      | _ => (expression syntax_ source).map fun (raw, after) => (First.value raw, after)
    match one with
    | some (first, ⟨.mark "}", _⟩ :: after) => some ([first], after)
    | some (first, ⟨.mark ",", _⟩ :: rest) => (firstValues syntax_ rest).map fun (more, after) => (first :: more, after)
    | _ => none

/-- The first values of an array in one row. A group fills a whole row of the sizes `rows`. -/
partial def oneRow (rows : List Nat) (parts : List First) : Option (List Raw) :=
  parts.foldl (fun made part => made.bind fun made =>
    match part with
    | .value raw => some (made ++ [raw])
    | .group parts =>
      let size := rows.foldl (· * ·) 1
      (oneRow (rows.drop 1) parts).bind fun inner =>
        if rows.isEmpty || made.length % size != 0 || inner.length > size then none
        else some (made ++ inner ++ List.replicate (size - inner.length) (.num 0 false "0"))) (some [])

/-- A size as a signed word. None where it is a constant below 1, which no array has. -/
def sizeOf (e : Expr) : Option Expr :=
  -- a size of 64 places keeps its value in no signed word
  if e.type.places == 64 then none
  else match castTo .int e with
  | .num _ n => if 1 ≤ n then some (.num .int n) else none
  | e => some e

def constant : Expr → Option Nat
  | .num _ n => some n.toNat
  | _ => none

/-- The first values of an array with the constant sizes `rows` after its first one. The zeros at the end go, since the
others are 0, and one value stays. -/
def firstOf (t : Ty) (values : List Expr) : List Expr :=
  let zero := fun (e : Expr) => match e with | .num _ n => n == 0 | _ => false
  match (values.reverse.dropWhile zero).reverse with
  | [] => [.num t 0]
  | values => values

/-- A C array: its sizes, its first values and what follows them. -/
def arrayC (forms : Forms) (marks : List String) (t : Ty) (x : String) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let state ← get
  if !fair x then
    askAt place s!"{x}, which is no name of a variable in each language"
    return none
  if (state.known.lookup x).isSome || state.arrays.any (fun a => a.name == x && a.type != t) then
    askAt place s!"a second {x} of another type"
    return none
  let (open_, rest) := match placed with
    | ⟨.mark "[", _⟩ :: ⟨.mark "]", _⟩ :: rest => (true, rest)
    | _ => (false, placed)
  let some (raws, rest) := indexes forms.syntax_ rest | return none
  let mut sizes := []
  for raw in rawArguments raws do
    let some (e, _) ← valueOf forms place raw | return none
    let some size := sizeOf e
      | askAt place s!"{x}, an array with a size below 1 or on 64 places"
        return none
    sizes := sizes ++ [size]
  let (parts, after) ← match rest with
    | ⟨.mark "=", _⟩ :: ⟨.mark "{", _⟩ :: rest => match firstValues forms.syntax_ rest with
      | some (parts, after) => pure (some parts, after)
      | none => return none
    | _ => pure (none, rest)
  let mut first := Expr.none
  let mut zeros := false
  if let some parts := parts then
    match (if open_ then sizes else sizes.drop 1).mapM constant with
    | some rows =>
      let some flat := oneRow rows parts | return none
      let mut values := []
      for raw in flat do
        let some (e, _) ← valueOf forms place raw | return none
        values := values ++ [castTo t e]
      let row := rows.foldl (· * ·) 1
      if open_ then
        if values.isEmpty then return none
        sizes := .num .int (((values.length + row - 1) / row : Nat) : Int) :: sizes
      match (sizes.head?.bind constant) with
      | some n =>
        if n * row < values.length then
          askAt place s!"more first values than {x} has places"
          return none
        first := argumentChain (firstOf t values)
      | none =>
        -- C++ gives zeros to a new array whose size is no constant, and C does it with a statement after it
        if firstOf t values != [.num t 0] then return none
        zeros := true
    | none => return none
  if sizes.isEmpty then return none
  if marks.contains "declare_constant" && first == .none then return none
  modify fun s => { s with
    seen := x :: s.seen, arrays := ⟨x, t, sizes.map constant, false, false⟩ :: s.arrays.filter (·.name != x)
    consts := if marks.contains "declare_constant" then x :: s.consts else s.consts.filter (· != x) }
  return some (underMarks marks (.array t x (argumentChain sizes) first (if zeros then .clear t x 0 .done else .done)), after)

/-- The declarators after a type, up to the semicolon. -/
partial def declared (forms : Forms) (nested : Bool) (marks : List String) (t : Ty) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let state ← get
  let ending := fun (first : Program) (rest : List Placed) => do
    match rest with
    | ⟨.mark ";", _⟩ :: after => return some (first, after)
    | ⟨.mark ",", _⟩ :: more => return (← declared forms nested marks t more).map fun (p, after) => (first.append p, after)
    | _ => return none
  match placed with
  | ⟨.name x, _⟩ :: rest =>
    if state.seen.contains x then
      askAt place s!"a second {x} where the first is in scope"
      return none
    if ((state.known.lookup x).getD t) != t || (state.arrays.any (·.name == x) && (rest.head?.map (·.token)) != some (.mark "[")) then
      askAt place s!"a second {x} of another type"
      return none
    let old := (state.known.lookup x).isSome && !state.bound.contains x
    if old && !marks.contains "declare_constant" && (state.marks.lookup x).getD [] != marks then
      askAt place s!"a second {x} with other words before its type"
      return none
    match rest with
    | ⟨.mark "[", at_⟩ :: rest =>
      let some (first, rest) ← arrayC forms marks t x (⟨.mark "[", at_⟩ :: rest) | return none
      ending first rest
    | ⟨.mark "=", _⟩ :: value =>
      let some (raw, rest) := expression forms.syntax_ value | return none
      let some e ← valueAs forms place t raw | return none
      if marks.contains "declare_constant" then
        let some first ← boundTo place x t marks e | return none
        return ← ending first rest
      -- in a block, it belongs to the block, where no other block declares one with no value
      if nested && !old then
        let some first ← ownTo place x t e | return none
        return ← ending (underMarks marks first) rest
      if !fair x then
        askAt place s!"{x}, which is no name of a variable in each language"
        return none
      give nested x t true marks
      let first := Program.set t x e .done
      ending (if marks.isEmpty || nested || old then first else .marks marks (.declare t x first)) rest
    | _ =>
      if !(rest.head?.map (·.token) == some (.mark ";") || rest.head?.map (·.token) == some (.mark ",")) then return none
      if !fair x then
        askAt place s!"{x}, which is no name of a variable in each language"
        return none
      if marks.contains "declare_constant" then return none
      give nested x t false marks
      -- a second turn, or a second block, starts with no value too
      modify fun s => { s with stale := if old || s.step.isSome then x :: s.stale else s.stale }
      ending (if old || nested then .done else underMarks marks (.declare t x .done)) rest
  | _ => return none

/-- The type of a place that a statement gives a value: a variable or an element. -/
def placeC (forms : Forms) (place : Nat) (raw : Raw) : Read (Option Expr) := do
  let state ← get
  match raw with
  | .name x =>
    if !state.seen.contains x then
      askAt place s!"{x}, which no declaration in scope gives"
      return none
    if state.names.arrays.any (·.name == x) then return none
    if !(← taking place x) then return none
    return some (.var ((state.known.lookup x).getD .word) x)
  | .at_ x _ =>
    if !(← taking place x) then return none
    return (← valueOf forms place raw).map (·.1)
  | _ => return none

/-- The program that gives a place the value of an expression. -/
def gives (nested : Bool) (place : Nat) (target e : Expr) : Read (Option Program) := do
  match target with
  | .var t x => assigned nested place x t (castTo t e)
  | .at_ t x i => return some (.store t x i (castTo t e) .done)
  | _ => return none

/-- 1 where the expression holds a call or changes a variable, so that it cannot run twice. -/
def Expr.calling : Expr → Bool
  | .call .. | .assign .. | .post .. => true
  | .var .. | .num .. | .none | .ref .. | .length _ => false
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.calling l || Expr.calling r
  | .un _ _ l | .cast _ l | .unless l | .at_ _ _ l => Expr.calling l
  | .pick _ t a b => Expr.calling t || Expr.calling a || Expr.calling b

/-- An assignment of C to one place or to more, and one that holds an operator. -/
partial def assignmentC (forms : Forms) (nested : Bool) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let stepped := fun (mark : String) => if mark == "++" then some Bin.add else if mark == "--" then some Bin.sub else none
  let changed := fun (op : Bin) (raw : Raw) (e : Expr) (rest : List Placed) => do
    let ⟨.mark ";", _⟩ :: after := rest | return none
    let some target ← placeC forms place raw | return none
    if !(← valued false place (match target with | .var _ x => [x] | _ => [])) then return none
    -- the index of the element runs twice here
    if Expr.calling target then return none
    match target with
    | .var .word x => return some (updated forms.wraps op .word x e, after)
    | _ => return (← gives nested place target (joined forms.wraps op target e)).map (·, after)
  match placed with
  | ⟨.mark mark, _⟩ :: rest =>
    let some op := stepped mark | return none
    let some (raw, rest) := single forms.syntax_ rest | return none
    changed op raw (.num .int 1) rest
  | _ =>
    let some (raw, rest) := single forms.syntax_ placed | return none
    match rest with
    | ⟨.mark "=", _⟩ :: _ =>
      let mut targets := [raw]
      let mut rest := rest.drop 1
      while true do
        match single forms.syntax_ rest with
        | some (next, ⟨.mark "=", _⟩ :: more) =>
          targets := next :: targets
          rest := more
        | _ => break
      let some (value, ⟨.mark ";", _⟩ :: after) := expression forms.syntax_ rest | return none
      let some (e, _) ← valueOf forms place value | return none
      let mut program := Program.done
      let mut value := e
      for raw in targets do
        let some target ← placeC forms place raw | return none
        if targets.length > 1 && Expr.calling target then return none
        let some made ← gives nested place target value | return none
        program := program.append made
        -- the value of an assignment is the value of its place after it
        value := match e with | .num .. => castTo target.type value | _ => target
      return some (program, after)
    | ⟨.mark mark, _⟩ :: rest =>
      match stepped mark with
      | some op => changed op raw (.num .int 1) rest
      | none =>
        let word := String.ofList (mark.toList.dropLast)
        let some (op, _) := forms.bins.find? (fun (_, form) => match form with | .bin m _ _ => m == word && mark.endsWith "=" | _ => false) | return none
        let some (value, rest) := expression forms.syntax_ rest | return none
        let some (e, _) ← valueOf forms place value | return none
        changed op raw e rest
    | _ => return none

/-- A statement of C with no block in it. -/
def simpleC (language : Language) (forms : Forms) (nested : Bool) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let mark := (← get).holes.length
  if let some made ← shared language forms placed then return some made
  if (← get).holes.length != mark then return none
  let (marks, typed_) := marksAt forms.said valueWords placed
  if let some (t, rest) := typeAt forms.syntax_.types typed_ then return ← declared forms nested marks t rest
  if let some made ← assignmentC forms nested placed then return some made
  if (← get).holes.length != mark then return none
  jumps forms placed fun rest => match rest with
    | ⟨.mark ";", _⟩ :: after => some after
    | _ => none

/-- The parts of `placed` between the marks `mark` that no bracket holds. -/
def pieces (mark : String) (placed : List Placed) : List (List Placed) :=
  let rec go : Nat → List Placed → List Placed × List (List Placed)
    | _, [] => ([], [])
    | depth, p :: rest =>
      if depth == 0 && p.token == .mark mark then let (first, more) := go 0 rest; ([], first :: more)
      else
        let opens := p.token == .mark "(" || p.token == .mark "[" || p.token == .mark "{"
        let closes := p.token == .mark ")" || p.token == .mark "]" || p.token == .mark "}"
        let (first, more) := go (if opens then depth + 1 else if closes then depth - 1 else depth) rest
        (p :: first, more)
  let (first, more) := go 0 placed
  first :: more

/-- The tokens of the header of a `for`, up to its parenthesis, and those after it. -/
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
        let (yes, no) ← branched (withNotes (statementC language forms true 0)) do
          match (← get).rest with
          | ⟨.name "else", _⟩ :: rest =>
            modify ({ · with rest := rest })
            withNotes (statementC language forms true 0)
          | _ => return .done
        return ← raised nested (.branch t yes no .done)
    asked forms placed mark
  | ⟨.name "while", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    if let some (raw, ⟨.mark ")", _⟩ :: body) := expression forms.syntax_ after then
      if let some t ← testOf forms place raw then
        modify ({ · with rest := body })
        let made ← looped .done (withNotes (statementC language forms true 0))
        return ← raised nested (.loop t made .done)
    asked forms placed mark
  | ⟨.name "for", _⟩ :: ⟨.mark "(", _⟩ :: after =>
    let made ← inScope (α := Option Program) do
      let (header, body) := stepOf 0 after
      let [first, test, step] := pieces ";" header | return none
      let some first ← headC language forms first | return none
      let test ← match test with
        | [] => pure (some Expr.none)
        | test => match expression forms.syntax_ test with
          | some (raw, []) => testOf forms place raw
          | _ => pure none
      let some t := test | return none
      let some step ← simplesC language forms step | return none
      modify ({ · with rest := body })
      let inner ← looped .done (withNotes (statementC language forms true 0))
      return some (.for_ first t step inner .done)
    match made with
    | some program => raised nested program
    | none => asked forms placed mark
  | _ =>
    -- a function that the source does not have can be another name of one of the library
    if let ⟨.name f, _⟩ :: ⟨.mark "(", _⟩ :: _ := placed then
      if (called (← get).functions f).isNone && depth < 6 then
        if let some (again, marks) := mended language forms.syntax_ placed then
          modify ({ · with rest := again })
          return underMarks marks (← statementC language forms nested (depth + 1))
    match ← simpleC language forms nested placed with
    | some (program, after) =>
      modify ({ · with rest := after })
      return program
    | none =>
      if (← get).holes.length == mark && depth < 6 then
        if let some (again, marks) := mended language forms.syntax_ placed then
          modify ({ · with rest := again })
          return underMarks marks (← statementC language forms nested (depth + 1))
      asked forms placed mark

/-- The statements of a part of a `for`, with a comma between each two. -/
partial def simplesC (language : Language) (forms : Forms) (placed : List Placed) : Read (Option Program) := do
  let mut program := Program.done
  for one in (if placed.isEmpty then [] else pieces "," placed) do
    let some (made, []) ← simpleC language forms true (one ++ [⟨.mark ";", placeOf one⟩]) | return none
    program := program.append made
  return some program

/-- The first part of a `for`. The variables that it declares belong to the loop. -/
partial def headC (language : Language) (forms : Forms) (placed : List Placed) : Read (Option Program) := do
  let (marks, typed_) := marksAt forms.said valueWords placed
  let some (t, rest) := typeAt forms.syntax_.types typed_ | simplesC language forms placed
  if marks.contains "declare_constant" then return none
  let mut program := Program.done
  for one in pieces "," rest do
    let ⟨.name x, place⟩ :: ⟨.mark "=", _⟩ :: value := one | return none
    let some (raw, []) := expression forms.syntax_ value | return none
    let some e ← valueAs forms place t raw | return none
    let some made ← ownTo place x t e | return none
    program := program.append made
  return some (underMarks marks program)

/-- The statements up to the brace that closes the block. -/
partial def blockC (language : Language) (forms : Forms) (nested : Bool) : Read Program := do
  let state ← get
  match state.rest with
  | [] =>
    askAt 1 "a block that does not close"
    return .done
  | ⟨.mark "}", place⟩ :: after =>
    let (first, others) := state.notes.span fun n => n.line < place || (n.line == place && !n.closing)
    modify ({ · with rest := after, notes := others })
    return noted first
  | ⟨.name "return", _⟩ :: ⟨.num "0", _⟩ :: ⟨.mark ";", _⟩ :: ⟨.mark "}", place⟩ :: after =>
    -- the last statement of the main program
    if !nested && !state.inside then
      modify ({ · with rest := ⟨.mark "}", place⟩ :: after })
      return ← blockC language forms nested
    statements_
  | _ => statements_
where
  statements_ : Read Program := do
    let first ← withNotes do
      match (← get).rest with
      | ⟨.mark "{", _⟩ :: after =>
        -- a block alone, whose variables end with it
        modify ({ · with rest := after })
        let inner ← inScope (blockC language forms true)
        raised nested (.branch .none inner .done .done)
      | _ => statementC language forms nested 0
    return first.append (← blockC language forms nested)

end

/-- The parameters of a function of C up to the parenthesis that closes them. A declaration can leave out a name. -/
partial def parametersC (forms : Forms) (placed : List Placed) : Option (List Parameter × List Placed) :=
  match placed with
  | ⟨.mark ")", _⟩ :: after => some ([], after)
  | ⟨.name "void", _⟩ :: ⟨.mark ")", _⟩ :: after => some ([], after)
  | _ =>
    let (marks, placed) := marksAt forms.said valueWords placed
    (typeAt forms.syntax_.types placed).bind fun (t, rest) =>
    -- `star` is 1 for `*x`, and `open_` is 1 where the first size is not there
    let fixed := bare (tokensOf false ((forms.said.lookup "address_constant").getD ""))
    let own := if (past fixed rest).isSome then ["address_constant"] else []
    -- `bare_` is 1 for `x[]`
    let (star, x, open_, bare_, rest) := match rest with
      | ⟨.mark "(", _⟩ :: ⟨.mark "*", _⟩ :: ⟨.name x, _⟩ :: ⟨.mark ")", _⟩ :: rest => (false, x, true, false, rest)
      | rest =>
        let (star, rest) := match past fixed rest, rest with
          | some rest, _ => (true, rest)
          | none, ⟨.mark "*", _⟩ :: rest => (true, rest)
          | none, rest => (false, rest)
        let (x, rest) := match rest with
          | ⟨.name x, _⟩ :: rest => (x, rest)
          | _ => ("", rest)
        match rest with
          | ⟨.mark "[", _⟩ :: ⟨.mark "]", _⟩ :: rest => (star, x, true, true, rest)
          | rest => (star, x, false, false, rest)
    (indexes forms.syntax_ rest).bind fun (sizes, rest) =>
      let sizes := rawArguments sizes
      -- C gives the first size to no one, but it runs its expression at each call (C11 6.9.1 paragraph 10)
      let still := open_ || (match sizes.head? with | none | some (.num ..) => true | _ => false)
      let shape : Shape := match open_, sizes.head? with
        | false, some (.num n _ _) => .sized n
        | _, _ => if bare_ then .bare else .pointer
      let rows := (if open_ then sizes else sizes.drop 1).mapM fun size => match size with
        | .num n _ _ => if n == 0 then none else some n
        | _ => none
      rows.bind fun rows =>
        if !still || shape == .sized 0 || (star && (open_ || !sizes.isEmpty)) then none
        else
          let one : Parameter := ⟨x, t, star || open_ || !sizes.isEmpty, rows, marks ++ own, shape⟩
          match rest with
          | ⟨.mark ")", _⟩ :: after => some ([one], after)
          | ⟨.mark ",", _⟩ :: more => (parametersC forms more).map fun (others, after) => (one :: others, after)
          | _ => none

/-- The body of a function, read with its parameters alone in scope. -/
def bodied (place : Nat) (f : Function) (body : Read Program) : Read Function := do
  let before ← get
  let names := f.parameters.map (·.name)
  for x in names do
    if !fair x then askAt place s!"{x}, which is no name of a variable in each language"
  if names.eraseDups.length != names.length then askAt place s!"two parameters of {f.name} with one name"
  for x in names.filter before.seen.contains do askAt place s!"a second {x} where the first is in scope"
  let arrays := (f.parameters.filter (·.array)).map fun p => (⟨p.name, p.type, none :: p.rows.map some, true, false⟩ : Array_)
  modify fun s => { s with
    known := f.values ++ before.known, sure := f.values.map (·.1) ++ before.sure, seen := names ++ before.seen, lifted := [], answer := f.answer, inside := true, step := none, arrays := arrays ++ before.arrays, stale := []
    bound := [], marks := [], consts := (f.parameters.filter (·.marks.contains "declare_constant")).map (·.name) ++ before.consts }
  let mark := (← get).holes.length
  let body ← body
  if f.answer.isSome && !Program.ends body && (← get).holes.length == mark then
    askAt place s!"a path of {f.name} that gives no answer"
  modify fun s => { s with
    known := before.known, sure := before.sure, seen := before.seen, lifted := [], answer := none, inside := false, step := none, arrays := before.arrays, stale := []
    bound := [], marks := [], consts := before.consts }
  return { f with body := settled true body }

/-- `f` among the functions that a call can reach. -/
def entered (f : Function) : Read Unit := modify fun s =>
  { s with functions := s.functions.filter (·.name != f.name) ++ [f] }

/-- 1 where the value needs no run, as C asks of a first value outside a function (C11 6.7.9 paragraph 4). -/
def fixedValue (e : Expr) : Bool := (Expr.names e).isEmpty && !Expr.calling e && !holds e
where
  holds : Expr → Bool
    | .at_ .. | .ref .. | .length _ => true
    | .var .. | .num .. | .none | .post .. => false
    | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => holds l || holds r
    | .un _ _ l | .cast _ l | .unless l | .call _ _ l | .assign _ _ l => holds l
    | .pick _ t a b => holds t || holds a || holds b

/-- One variable outside the functions as a statement of `statics`. An array there has zeros where C gives it no values, and
no size and no value needs a run. None where the statement makes none. -/
def fileVariable : Program → Option Program
  | .marks ws rest => (fileVariable rest).map (.marks ws)
  | .set t x e .done | .bind t x e .done => if fixedValue e then some (.bind t x e .done) else none
  | .array t x sizes first rest =>
    let first := if first == .none then .arg (.num t 0) .none else first
    if fixedValue sizes && fixedValue first && (rest == .done || rest == .clear t x 0 .done) then some (.array t x sizes first .done) else none
  | _ => none

/-- `made` among the variables outside the functions, which each function after it has. -/
def filed (x : String) (made : Program) : Read Unit := modify fun s =>
  { s with statics := s.statics.append made, shared := if made.sets.isEmpty then s.shared else x :: s.shared }

/-- The declarators of variables outside the functions of C, with the bridge words `marks` before their type. -/
def fileVariables (forms : Forms) (functions : List Function) (main : Option Program) (marks : List String) (t : Ty) (placed : List Placed) :
    Read Bool := do
  for one in pieces "," placed do
    let ⟨.name x, place⟩ :: rest := one | return false
    -- a function before it that has a variable with its name would take this one in its place
    let taken := functions.any fun f => f.parameters.any (·.name == x) || f.body.sets.any (·.1 == x) || f.body.makes.contains x
    if taken || (main.map fun p => p.sets.any (·.1 == x) || p.makes.contains x).getD false then
      askAt place s!"a second {x} where another one has its name"
      return false
    if !fair x then
      askAt place s!"{x}, which is no name of a variable in each language"
      return false
    let state ← get
    if state.seen.contains x then
      -- a declaration again of the same variable changes nothing
      if rest.isEmpty && state.known.lookup x == some t then continue
      askAt place s!"a second {x} where the first is in scope"
      return false
    match rest with
    | ⟨.mark "[", _⟩ :: _ =>
      if marks.contains "global_unit" then return false
      let some (made, []) ← arrayC forms marks t x rest | return false
      let some made := fileVariable made | return false
      filed x made
    | [] =>
      if marks.contains "global_unit" then return false
      give false x t
      filed x (underMarks marks (.bind t x (.num t 0) .done))
    | ⟨.mark "=", _⟩ :: value =>
      let some (raw, []) := expression forms.syntax_ value | return false
      let some e ← valueAs forms place t raw | return false
      if !fixedValue e then
        askAt place s!"a first value of {x} that a run would have to find"
        return false
      give false x t
      filed x (underMarks marks (.bind t x e .done))
    | _ => return false
    if marks.contains "declare_constant" then modify fun s => { s with consts := x :: s.consts }
  return true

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
  | [] =>
    let last ← notesBefore ((← get).notes.foldl (fun most n => max most (n.line + 1)) 0)
    return (functions, main.map fun main => settled false (main.append last))
  | ⟨.mark ";", _⟩ :: after =>
    modify ({ · with rest := after })
    partsC language forms functions main
  | _ =>
    if let some head := heads.find? (fun head => bare (placed.take head.length) == head) then
      modify ({ · with rest := placed.drop head.length, lifted := [], stale := [], bound := [], marks := [] })
      let file ← get
      let before ← notesBefore place
      let program := before.append (← blockC language forms false)
      let program := program.append (← notesBeside)
      -- what follows the main program does not have its variables
      modify ({ · with known := file.known, sure := file.sure, seen := file.seen, arrays := file.arrays, consts := file.consts, lifted := [], stale := [], bound := [], marks := [] })
      if main.isSome then askAt place "a second main"
      return ← partsC language forms functions (some program)
    let (marks, start) := marksAt forms.said unitWords placed
    let answer : Option (Option Ty × List Placed) := match start with
      | ⟨.name "void", _⟩ :: rest => some (none, rest)
      | _ => (typeAt forms.syntax_.types start).map fun (t, rest) => (some t, rest)
    if let some (answer, ⟨.name name, _⟩ :: ⟨.mark "(", _⟩ :: rest) := answer then
      if let some (parameters, after) := parametersC forms rest then
        -- the words of an earlier declaration hold for the function too
        let earlier := ((called (← get).functions name).map (·.marks)).getD []
        let f : Function := ⟨name, parameters, answer, .done, [], (earlier ++ marks).eraseDups⟩
        match after with
        | ⟨.mark ";", _⟩ :: after =>
          if name != "main" then
            -- a declaration of a function of the library changes nothing
            if !["abort", "exit", "memset"].contains name then
              let held := ((called (← get).functions name).map (·.body)).getD .done
              entered { f with body := held }
            modify ({ · with rest := after })
            return ← partsC language forms functions main
        | ⟨.mark "{", _⟩ :: body =>
          if name != "main" then
            if !fair name || inLibrary name then askAt place s!"{name}, which is no name of a function in each language"
            if functions.any (·.name == name) then askAt place s!"a second function {name}"
            -- C does not say which definition a call of an inline function uses where the file has no other one
            let alone := f.marks.contains "unit_copy" && !f.marks.contains "file_unit" && !f.marks.contains "global_unit"
            let answer := ((language.dirty.find? (·.step == "inline_alone")).map (·.answer)).getD "ask"
            if alone && answer != "extern" then askAt place s!"{name}, an inline function with no definition for the other files"
            let f := if alone then { f with marks := "global_unit" :: f.marks } else f
            entered f
            let (before, others) := (← get).notes.span (·.line < place)
            modify ({ · with rest := body, notes := others })
            let whole ← bodied place { f with notes := before.map (·.remark) } do
              return (← blockC language forms false).append (← notesBeside)
            entered whole
            return ← partsC language forms (functions ++ [whole]) main
        | _ => pure ()
    -- a variable outside the functions
    let mark := (← get).holes.length
    if let some (some t, rest) := answer then
      let (words, after) := rest.span (·.token != .mark ";")
      if !after.isEmpty then
        let before ← get
        let first ← notesBefore place
        modify fun s => { s with statics := s.statics.append first }
        if ← fileVariables forms functions main marks t words then
          modify ({ · with rest := after.drop 1 })
          let beside ← notesBeside
          modify fun s => { s with statics := s.statics.append beside }
          return ← partsC language forms functions main
        if (← get).holes.length == mark then set before
    let _ ← asked forms placed mark
    partsC language forms functions main

def sourceC (language : Language) (forms : Forms) : Read Source := do
  let placed := (← get).rest
  let isLine := fun (p : Placed) => match p.token with | .line _ => true | _ => false
  for p in placed.filter isLine do
    if !(includes language).contains p.token then askAt p.place (Token.shown p.token)
  let (top, notes) := topNotes ((placed.head?.map isLine).getD false) (placed.head?.map (·.place)) (← get).notes
  modify ({ · with rest := placed.filter (fun p => !isLine p), notes := notes })
  let (functions, main) ← partsC language forms [] none
  if main.isNone && (← get).holes.isEmpty then askAt 1 "a source with no main"
  return ⟨functions, main.getD .done, top, settled false (← get).statics⟩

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

def Line.note (line : Line) : Bool := match line.words with | [⟨.note .., _⟩] => true | _ => false

/-- The lines of a source with each comment among them. A comment at the end of the head of a block is the first
line of that block. One on a line of its own keeps its margin where a block has that margin and the next code is no deeper. Else it takes the margin of the next line. -/
partial def mergedLines (open_ : List Nat) (last : Option Line) (code : List Line) (notes : List Note) : List Line :=
  match notes with
  | [] => code
  | n :: others =>
    let next := code.head?
    if (next.map fun line => decide (placeOf line.words ≤ n.line)).getD false then
      match code with
      | [] => []
      | line :: code => line :: mergedLines (line.margin :: open_.filter (· < line.margin)) (some line) code notes
    else
      let after := (next.map (·.margin)).getD 0
      let before := (last.map (·.margin)).getD 0
      let head := (last.map fun line => (line.words.getLast?.map (·.token)) == some (.mark ":")).getD false
      let margin := if head && before < after then after
        else if !n.own then before
        else if open_.contains n.margin && after ≤ n.margin then n.margin else after
      ⟨margin, [⟨.note (!n.own) n.remark, n.line⟩]⟩ :: mergedLines open_ last code others

/-- The lines of the block that is deeper than `margin`, and those after it. -/
def deeper (margin : Nat) (lines : List Line) : List Line × List Line := lines.span (margin < ·.margin)

/-- The sizes of a type of Python up to the parenthesis that closes it, from the first one of C to the last. Python writes
them the other way around. -/
partial def sizesPython (syntax_ : Syntax_) (placed : List Placed) : Option (List Raw × List Placed) :=
  match placed with
  | ⟨.mark ")", _⟩ :: after => some ([], after)
  | ⟨.mark "*", _⟩ :: rest => (operand syntax_ rest).bind fun (raw, rest) =>
    (sizesPython syntax_ rest).map fun (more, after) => (more ++ [raw], after)
  | _ => none

/-- The first values of a Python array up to the parenthesis that closes them. An array with rows has a group for each
row. -/
partial def firstPython (syntax_ : Syntax_) (depth : Nat) (placed : List Placed) : Option (List First × List Placed) :=
  match placed with
  | ⟨.mark ")", _⟩ :: after => some ([], after)
  | _ =>
    let one : Option (First × List Placed) := match depth, placed with
      | 0, _ | 1, _ => (expression syntax_ placed).map fun (raw, after) => (First.value raw, after)
      | depth + 1, ⟨.mark "(", _⟩ :: rest => (firstPython syntax_ depth rest).map fun (parts, after) => (First.group parts, after)
      | _, _ => none
    match one with
    | some (first, ⟨.mark ")", _⟩ :: after) => some ([first], after)
    | some (first, ⟨.mark ",", _⟩ :: rest) => (firstPython syntax_ depth rest).map fun (more, after) => (first :: more, after)
    | _ => none

/-- A new Python array: its sizes, its first values and what follows them. Elements that are objects have no
value. Those of another array are 0 where no first value gives them one. -/
def arrayPython (forms : Forms) (t : Ty) (x : String) (unset : Bool) (placed : List Placed) : Read (Option (Program × List Placed)) := do
  let place := placeOf placed
  let state ← get
  if !fair x || (state.known.lookup x).isSome || state.seen.contains x || state.arrays.any (fun a => a.name == x && a.type != t) then
    askAt place s!"{x}, which is no name of a new array here"
    return none
  let some (raws, ⟨.mark "(", _⟩ :: rest) := sizesPython forms.syntax_ placed | return none
  let some (parts, after) := firstPython forms.syntax_ raws.length rest | return none
  if raws.isEmpty || (unset && !parts.isEmpty) then return none
  let mut sizes := []
  for raw in raws do
    let size ← match raw with
      | .num .. => valueAs forms place .int raw
      | .bin "or" raw (.name "None") =>
        if !state.marked then
          askAt place s!"a size of {x} that can be below 1, where Python stops and C does not"
          return none
        valueAs forms place .int raw
      | _ =>
        askAt place s!"{x}, an array whose size can be 0"
        return none
    let some size := size | return none
    let some size := sizeOf size
      | askAt place s!"{x}, an array with a size below 1 or on 64 places"
        return none
    sizes := sizes ++ [size]
  let mut first := Expr.none
  if !parts.isEmpty then
    let some (n :: rows) := sizes.mapM constant | return none
    let some flat := oneRow rows parts | return none
    if n * rows.foldl (· * ·) 1 < flat.length then return none
    let mut values := []
    for raw in flat do
      let some e ← valueAs forms place t raw | return none
      values := values ++ [e]
    first := argumentChain (firstOf t values)
  modify fun s => { s with seen := x :: s.seen, arrays := ⟨x, t, sizes.map constant, false, unset⟩ :: s.arrays.filter (·.name != x) }
  return some (.array t x (argumentChain sizes) first (if unset || !parts.isEmpty then .done else .clear t x 0 .done), after)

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
    if !(← taking place x) then return none
    if state.arrays.any (·.name == x) then
      askAt place s!"a second {x} of another type"
      return none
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
  | ⟨.name x, _⟩ :: ⟨.mark "=", _⟩ :: ⟨.mark "(", at_⟩ :: rest =>
    match typeAt forms.syntax_.types rest with
    | some (t, ⟨.mark "*", at_⟩ :: words) =>
      modify fun s => { s with consts := s.consts.filter (· != x) }
      arrayPython forms t x false (⟨.mark "*", at_⟩ :: words)
    | _ => value x none (⟨.mark "(", at_⟩ :: rest)
  | ⟨.name x, _⟩ :: ⟨.mark "=", _⟩ :: words => value x none words
  | ⟨.name x, _⟩ :: ⟨.mark "[", _⟩ :: ⟨.mark ":", _⟩ :: _ =>
    let some held := state.names.arrays.find? (·.name == x) | return none
    if held.parameter || !(← taking place x) then return none
    let some (byte, after) := filledWith held placed | return none
    return some (.clear held.type x byte .done, after)
  | ⟨.name _, _⟩ :: ⟨.mark "[", _⟩ :: _ =>
    let some (raw, ⟨.mark "=", _⟩ :: words) := single forms.syntax_ placed | return none
    let some (.at_ t x i, _) ← valueOf forms place raw | return none
    if !(← taking place x) then return none
    let some (raw, after) := expression forms.syntax_ words | return none
    return (← valueAs forms place t raw).map (.store t x i · .done, after)
  | ⟨.name x, _⟩ :: ⟨.mark ":", _⟩ :: rest =>
    let (rest, marks) := unwrapped forms.said rest
    match typeAt forms.syntax_.types rest with
    | some (t, ⟨.mark "=", _⟩ :: words) =>
      let own := nested && !((state.known.lookup x).isSome && !state.bound.contains x)
      if own && !marks.contains "declare_constant" then
        let some (raw, after) := expression forms.syntax_ words | return none
        let some e ← valueAs forms place t raw | return none
        return (← ownTo place x t e).map fun first => (underMarks marks first, after)
      if marks.isEmpty then return ← value x (some t) words
      if !marks.contains "declare_constant" || ((state.known.lookup x).getD t) != t || state.arrays.any (·.name == x) then
        askAt place s!"{x}, which is no name of a new const here"
        return none
      let some (raw, after) := expression forms.syntax_ words | return none
      let some e ← valueAs forms place t raw | return none
      return (← boundTo place x t marks e).map (·, after)
    | some (t, []) =>
      -- a note with no value declares the variable, and a second one changes nothing
      if !fair x || state.arrays.any (·.name == x) then
        askAt place s!"{x}, which is no name of a variable in each language"
        return none
      if marks.contains "declare_constant" then return none
      match if state.bound.contains x then none else state.known.lookup x with
      | some old =>
        if old != t || (state.marks.lookup x).getD [] != marks then
          askAt place s!"a second {x} of another type"
          return none
        return some (.done, [])
      | none =>
        give nested x t false marks
        return some (if nested then .done else underMarks marks (.declare t x .done), [])
    | some _ => return none
    | none =>
      -- an array whose elements have no value yet
      let some rest := past (bare (tokensOf true "ctypes.Array[")) rest | return none
      let some (t, rest) := typeAt forms.syntax_.types rest | return none
      let some rest := past (bare (tokensOf true "] = (")) rest | return none
      let made ← match past (bare (tokensOf true "ctypes.py_object")) rest with
        | some rest => if marks.contains "declare_constant" then pure none else arrayPython forms t x true rest
        | none => match typeAt forms.syntax_.types rest with
          | some (u, rest) => if t == u then arrayPython forms t x false rest else pure none
          | none => pure none
      modify fun s => { s with consts := if marks.contains "declare_constant" then x :: s.consts else s.consts.filter (· != x) }
      return made.map fun (program, after) => (underMarks marks program, after)
  | _ => jumps forms placed fun rest => if rest.isEmpty then some [] else none

/-- The note of the start of a loop of C, and that of its step. -/
def noteOfTurn (forms : Forms) (at_ : Nat) : String := "typing.Annotated[None, " ++ forms.turns.getD at_ "" ++ "]"

/-- A line at the start of a loop of C. A variable with its type there belongs to the loop. -/
def ownPython (language : Language) (forms : Forms) (placed : List Placed) : Read (Option Program) := do
  let place := placeOf placed
  if let ⟨.name x, _⟩ :: ⟨.mark ":", _⟩ :: rest := placed then
    let (rest, marks) := unwrapped forms.said rest
    let some (t, ⟨.mark "=", _⟩ :: words) := typeAt forms.syntax_.types rest | return none
    if marks.contains "declare_constant" then return none
    let some (raw, []) := expression forms.syntax_ words | return none
    let some e ← valueAs forms place t raw | return none
    return (← ownTo place x t e).map (underMarks marks)
  let some (program, []) ← simplePython language forms true placed | return none
  return some program

mutual

/-- A `for` of Python over a range, as the loop that has the same turns. -/
partial def rangePython (language : Language) (forms : Forms) (place : Nat) (note : Option Ty) (x : String) (words : List Placed)
    (body : List Line) : Read (Option Program) := do
  let ⟨.name "range", _⟩ :: ⟨.mark "(", _⟩ :: words := words | return none
  let some (raws, [⟨.mark ":", _⟩]) := arguments forms.syntax_ words | return none
  if !body.any (!·.note) then return none
  let (start, last) ← match rawArguments raws with
    | [last] => pure (Raw.num 0 true "0", last)
    | [start, last] => pure (start, last)
    | _ => return none
  let some a ← valueOf forms place start | return none
  let some b ← valueOf forms place last | return none
  let made : Except String (Ty × Expr × Expr) := match note with
    | some t => do return (t, ← typed t a, ← typed t b)
    | none => paired a b
  match made with
  | .error question =>
    if question != "" then askAt place question
    return none
  | .ok (t, start, last) =>
    inScope do
      let some first ← ownTo place x t start | return none
      -- the body cannot give the variable a value that the next turn reads
      modify fun s => { s with consts := x :: s.consts }
      let inner ← looped .done (blockPython language forms true body)
      if !steady (← get).shared x last inner then
        askAt place s!"a range whose end the loop of {x} can change, where Python reads it once"
        return none
      return some (.for_ first (.cmp .lt t (.var t x) last) (oneMore t x) inner .done)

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
        if let [⟨.note beside t, _⟩] := line.words then return .note beside t (← go rest)
        let (program, after) ← statementPython language forms nested 0 line rest
        -- a line that gives no statement has no comment at its end
        let after := match program, after with
          | .done, ⟨margin, [⟨.note true t, at_⟩]⟩ :: more => ⟨margin, [⟨.note false t, at_⟩]⟩ :: more
          | _, after => after
        return program.append (← go after)
    go lines

partial def statementPython (language : Language) (forms : Forms) (nested : Bool) (depth : Nat) (line : Line) (rest : List Line) :
    Read (Program × List Line) := do
  let place := placeOf line.words
  let mark := (← get).holes.length
  let (body, after) := deeper line.margin rest
  let coded := body.any (!·.note)
  let question : Read (Program × List Line) := do
    if (← get).holes.length == mark then askAt place (wordsOf (line.words.take 24))
    return (.done, after)
  let testAnd := fun (words : List Placed) => do
    match expression forms.syntax_ words with
    | some (raw, [⟨.mark ":", _⟩]) => if !coded then pure none else testOf forms place raw
    | _ => pure none
  -- the loop of C that has a start and a step, with a note before each of the two
  if bare line.words == turnLine forms 0 then
    let (firsts, others) := rest.span fun l => l.margin == line.margin && (l.words.head?.map (·.token)) != some (.name "while")
    let loop :: more := others | return ← question
    if loop.margin != line.margin then return ← question
    let (body, after) := deeper line.margin more
    let made ← inScope (α := Option Program) do
      let mut first := Program.done
      for l in firsts do
        let some one ← ownPython language forms l.words | return none
        first := first.append one
      let test ← match loop.words with
        | [⟨.name "while", _⟩, ⟨.name "True", _⟩, ⟨.mark ":", _⟩] => pure (some Expr.none)
        | _ :: words => match expression forms.syntax_ words with
          | some (raw, [⟨.mark ":", _⟩]) => testOf forms place raw
          | _ => pure none
        | [] => pure none
      let some t := test | return none
      let margin := (body.head?.map (·.margin)).getD 0
      let isStep := fun (l : Line) => l.margin == margin && bare l.words == turnLine forms 1
      let steps := (body.reverse.takeWhile (!isStep ·)).reverse
      if steps.length == body.length then return none
      let inner ← looped .done (blockPython language forms true (body.take (body.length - steps.length - 1)))
      let mut step := Program.done
      for l in steps do
        let some (one, []) ← simplePython language forms true l.words | return none
        step := step.append one
      let some inner := withoutStep step inner | return none
      return some (.for_ first t step inner .done)
    let some program := made
      | if (← get).holes.length == mark then askAt place "a loop of C with another start or step"
        return (.done, after)
    return (← raised nested program, after)
  -- the type of the variable of a range stands on the line before it
  if let ⟨.name x, _⟩ :: ⟨.mark ":", _⟩ :: type := line.words then
    if let some (t, []) := typeAt forms.syntax_.types type then
      if let loop :: more := rest then
        if let ⟨.name "for", _⟩ :: ⟨.name y, _⟩ :: ⟨.name "in", _⟩ :: words := loop.words then
          if x == y && loop.margin == line.margin then
            let (body, after) := deeper line.margin more
            if let some program ← rangePython language forms place (some t) x words body then return (← raised nested program, after)
            if (← get).holes.length == mark then askAt place (wordsOf loop.words)
            return (.done, after)
  match line.words with
  | ⟨.name "for", _⟩ :: ⟨.name x, _⟩ :: ⟨.name "in", _⟩ :: words =>
    match ← rangePython language forms place none x words body with
    | some program => return (← raised nested program, after)
    | none => question
  | [⟨.name "pass", _⟩] => if body.isEmpty then return (.done, after) else question
  | [⟨.name "if", _⟩, ⟨.name "True", _⟩, ⟨.mark ":", _⟩] =>
    if !coded then return ← question
    let inner ← inScope (blockPython language forms true body)
    return (← raised nested (.branch .none inner .done .done), after)
  | ⟨.name "if", _⟩ :: words =>
    match ← testAnd words with
    | none => question
    | some t =>
      -- the comment before an else is the first part of its block
      let (between, others) := after.span fun l => l.note && l.margin == line.margin
      let first := between.foldr (fun l rest => match l.words with | [⟨.note _ t, _⟩] => .note false t rest | _ => rest) Program.done
      let after := match others with
        | ⟨margin, ⟨.name word, _⟩ :: _⟩ :: _ => if margin == line.margin && (word == "else" || word == "elif") then others else after
        | _ => after
      let (no, last) : Read Program × List Line := match after with
        | ⟨margin, [⟨.name "else", _⟩, ⟨.mark ":", at_⟩]⟩ :: more =>
          if margin != line.margin then (pure .done, after)
          else
            let (other, last) := deeper line.margin more
            (do
              if !other.any (!·.note) then askAt at_ "else :"
              return first.append (← blockPython language forms true other), last)
        | ⟨margin, ⟨.name "elif", at_⟩ :: words⟩ :: more =>
          if margin != line.margin then (pure .done, after)
          else
            -- an elif is an if in the block of an else
            let whole := chain line.margin more
            (do
              let (made, _) ← statementPython language forms true 0 ⟨margin, ⟨.name "if", at_⟩ :: words⟩ whole.1
              return first.append made, whole.2)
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
        if let some (again, marks) := mended language forms.syntax_ line.words then
          let (program, after) ← statementPython language forms nested (depth + 1) { line with words := again } rest
          return (underMarks marks program, after)
      question
where
  /-- The line that notes the start of a loop of C, or its step. -/
  turnLine (forms : Forms) (at_ : Nat) : List Token := bare (tokensOf true (noteOfTurn forms at_))
  /-- The lines of an `elif` with each `elif` and `else` after it, and the lines after those. -/
  chain (margin : Nat) (lines : List Line) : List Line × List Line :=
    let (body, after) := deeper margin lines
    let (between, others) := after.span fun l => l.note && l.margin == margin
    match others with
    | ⟨m, ⟨.name word, at_⟩ :: words⟩ :: more =>
      if m == margin && (word == "elif" || word == "else") then
        let (others, last) := chain margin more
        (body ++ between ++ [⟨m, ⟨.name word, at_⟩ :: words⟩] ++ others, last)
      else (body, after)
    | _ => (body, after)

end

/-- The sizes after a type of Python, from the first one of C to the last, and what follows them. -/
def timed (placed : List Placed) : List Nat × List Placed :=
  let rec sizes : List Placed → List Nat × List Placed
    | ⟨.mark "*", _⟩ :: ⟨.num n, _⟩ :: rest => let (more, after) := sizes rest; (n.toNat! :: more, after)
    | rest => ([], rest)
  let (found, after) := sizes placed
  (found.reverse, after)

/-- The head of a function of Python: its name, its parameters and its answer, where its body gives one. -/
def headPython (forms : Forms) (line : Line) (body : List Line) : Option Function :=
  let answers := body.any fun l => match l.words with
    | ⟨.name "return", _⟩ :: _ :: _ => true
    | _ => false
  let rec parameters : Nat → List Placed → Option (List Parameter × List Placed)
    | 0, _ => none
    | n + 1, placed => match placed with
      | ⟨.mark ")", _⟩ :: after => some ([], after)
      | ⟨.name x, _⟩ :: rest =>
        let (rest, marks) := match rest with
          | ⟨.mark ":", at_⟩ :: note => ((⟨.mark ":", at_⟩ : Placed) :: (unwrapped forms.said note).1, (unwrapped forms.said note).2)
          | rest => (rest, ([] : List String))
        let (t, array, rows, shape, rest) : Ty × Bool × List Nat × Shape × List Placed := match rest with
          | ⟨.mark ":", _⟩ :: ⟨.name "ctypes", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "Array", _⟩ :: ⟨.mark "[", _⟩ :: note =>
            let found : Option (Ty × List Nat × List Placed) := (typeAt forms.syntax_.types note).map fun (t, note) => (t, timed note)
            match found with
            | some (t, rows, ⟨.mark "]", _⟩ :: after) => if rows.contains 0 then (.word, false, [], .pointer, rest) else (t, true, rows, .bare, after)
            | _ => (.word, false, [], .pointer, rest)
          | ⟨.mark ":", _⟩ :: ⟨.name "ctypes", _⟩ :: ⟨.mark ".", _⟩ :: ⟨.name "POINTER", _⟩ :: ⟨.mark "(", _⟩ :: note =>
            match (typeAt forms.syntax_.types note).bind fun (t, note) => (sizesPython forms.syntax_ note).map (t, ·) with
            | some (t, sizes, after) =>
              match sizes.mapM fun size => match size with | .num n _ _ => if n == 0 then none else some n | _ => none with
              | some rows => (t, true, rows, .pointer, after)
              | none => (.word, false, [], .pointer, rest)
            | none => (.word, false, [], .pointer, rest)
          | ⟨.mark ":", _⟩ :: note => match typeAt forms.syntax_.types note with
            | some (t, after) => match timed after with
              | (first :: rows, after) => if first == 0 || rows.contains 0 then (.word, false, [], .pointer, rest) else (t, true, rows, .sized first, after)
              | ([], after) => (t, false, [], .pointer, after)
            | none => (.word, false, [], .pointer, rest)
          | _ => (.word, false, [], .pointer, rest)
        match rest with
        | ⟨.mark ")", _⟩ :: after => some ([⟨x, t, array, rows, marks, shape⟩], after)
        | ⟨.mark ",", _⟩ :: more => (parameters n more).map fun (others, after) => (⟨x, t, array, rows, marks, shape⟩ :: others, after)
        | _ => none
      | _ => none
  match line.words with
  | ⟨.name "def", _⟩ :: ⟨.name name, _⟩ :: ⟨.mark "(", _⟩ :: rest =>
    match parameters rest.length rest with
    | some (parameters, [⟨.mark ":", _⟩]) => some ⟨name, parameters, if answers then some .word else none, .done, [], []⟩
    | some (parameters, ⟨.mark "->", _⟩ :: note) =>
      let (note, marks) := unwrapped forms.said note
      match note, typeAt forms.syntax_.types note with
      | _, some (t, [⟨.mark ":", _⟩]) => some ⟨name, parameters, some t, .done, [], marks⟩
      | [⟨.name "None", _⟩, ⟨.mark ":", _⟩], _ => if answers then none else some ⟨name, parameters, none, .done, [], marks⟩
      | _, _ => none
    | _ => none
  | _ => none

/-- The loop that runs a chain of calls. Python counts each call that waits for another, and it stops at about 1000. In a
chain, a function hands back the call that it waits for, and so no call waits in another. -/
def chainText : String :=
"def chain(call):
    waiting, answer = [call], None
    while waiting:
        try:
            waiting.append(waiting[-1].send(answer))
            answer = None
        except StopIteration as end:
            waiting.pop()
            answer = end.value
    return answer
"

/-- The class whose functions chain the operators on the values of a type, each with its form of the tables. Python reads
at most 200 parentheses in each other, and a chain holds none in another. `wide` is 1 where the program has the classes of the
wide types too. -/
def classText (language : Language) (wide : Bool) (t : Ty) : String :=
  let rows := rowsFor language t
  let name := className t
  let form := fun (word : String) => (((rowIn rows word).probe.splitOn "answer = ").getD 1 "")
  let two := fun (word result : String) =>
    s!"    def {word}(left, right):\n        return {result}({form word})\n\n" ++
      (if word == "shl" || word == "shr" then "" else s!"    def r_{word}(right, left):\n        return {result}({form word})\n\n")
  let one := fun (word body result : String) => s!"    def {linkName word}(left):\n        return {result}({body})\n\n"
  s!"class {name}(int):\n" ++ String.join (Bin.all.map fun op => two op.word name) ++ String.join (Cmp.all.map fun op => two op.word "I32") ++
    String.join (Un.all.map fun op => one op.word (form op.word) name) ++ one "unless" (form "unless") "I32" ++
    String.ofList ((String.join ((if wide then Ty.all else [.word, .int]).map fun u => one (linkCast u) (language.layout.gives u) (className u))).toList.dropLast)

/-- The classes of a program, those of the wide types only where it needs them. -/
def classTexts (language : Language) (wide : Bool) : List String := (if wide then Ty.all else [.word, .int]).map (classText language wide)

/-- How many parentheses of a line lie in each other at most. -/
def nested (words : List Placed) : Nat :=
  (words.foldl (fun (depth, most) p => match p.token with
    | .mark "(" | .mark "[" => (depth + 1, max most (depth + 1))
    | .mark ")" | .mark "]" => (depth - 1, most)
    | _ => (depth, most)) (0, 0)).2

/-- The note after the variables of a file with no function, since nothing else ends them. -/
def noteOfFile (language : Language) : String := "typing.Annotated[None, " ++ (rowOf language "declare_file").side.word ++ "]"

/-- A line that makes a variable outside the functions of Python. -/
def fileLine (language : Language) (forms : Forms) (line : Line) : Read (Option (String × Program)) := do
  let place := placeOf line.words
  let ⟨.name x, _⟩ :: rest := line.words | return none
  let made : Option Program ← match rest with
    | ⟨.mark ":", _⟩ :: note =>
      let (note, marks) := unwrapped forms.said note
      match typeAt forms.syntax_.types note with
      | some (t, ⟨.mark "=", _⟩ :: words) =>
        if (← get).seen.contains x then pure none
        else match expression forms.syntax_ words with
          | some (raw, []) => match ← valueAs forms place t raw with
            | some e =>
              give false x t
              if marks.contains "declare_constant" then modify fun s => { s with consts := x :: s.consts }
              pure (some (underMarks marks (.bind t x e .done)))
            | none => pure none
          | _ => pure none
      | _ => match ← simplePython language forms false line.words with
        | some (program, []) => pure (some program)
        | _ => pure none
    | ⟨.mark "=", _⟩ :: _ =>
      if (← get).seen.contains x then pure none
      else match ← simplePython language forms false line.words with
        | some (program, []) => pure (some program)
        | _ => pure none
    | _ => pure none
  return (made.bind fileVariable).map (x, ·)

def sourcePython (language : Language) (forms : Forms) (text : String) : Read Source := do
  let (code, notes) := parted forms.remarks 1 true 0 false (text.replace "\r" "").toList
  let lines := linesOf (String.ofList code)
  let headed := match lines with
    | ⟨_, ⟨.name "import", _⟩ :: _⟩ :: _ => true
    | _ => false
  let notes := gathered forms.remarks notes
  let (before, others) := notes.span fun n => n.remark != ⟨true, markSaid⟩
  let marked := !others.isEmpty
  -- each comment before the line that marks the source is at its top
  let (top, notes) := if marked then (before.map (·.remark), others.drop 1) else topNotes headed (lines.head?.map (placeOf ·.words)) notes
  modify ({ · with marked := marked })
  let lines := lines.dropWhile fun line => match line.words with
    | [⟨.name "import", _⟩, ⟨.name module, _⟩] => ["ctypes", "fractions", "math", "sys", "os", "struct", "typing"].contains module
    | _ => false
  -- the parts that the writer puts in front of a program, each of them whole
  let (lines, chaining) := (chainText :: classTexts language false ++ classTexts language true).foldl (fun (lines, chaining) part =>
    let own := linesOf part
    let same := (lines.take own.length).length == own.length &&
      ((lines.take own.length).zip own).all fun (a, b) => a.margin == b.margin && bare a.words == bare b.words
    if same then (lines.drop own.length, chaining || part == chainText) else (lines, chaining)) (lines, false)
  let lines := mergedLines [] none lines notes
  if let some first := lines.head? then
    if first.margin != 0 then askAt 1 "a margin before the first line"
  for line in lines do
    if nested line.words > 199 || line.margin > 396 then
      askAt (placeOf line.words) "a line with more parts in each other than Python reads"
  -- the variables outside the functions end at the note after them, or at the first function
  let isMark := fun (l : Line) => l.margin == 0 && bare l.words == bare (tokensOf true (noteOfFile language))
  let isHead := fun (l : Line) => l.margin == 0 && (l.words.head?.map (·.token)) == some (.name "def")
  let (region, lines) :=
    if lines.any isMark then (lines.takeWhile (!isMark ·), (lines.dropWhile (!isMark ·)).drop 1)
    else if lines.any isHead then
      let (region, others) := lines.span (!isHead ·)
      -- the comment right before a function belongs to it
      let own := (region.reverse.takeWhile fun l => match l.words with | [⟨.note beside _, _⟩] => !beside | _ => false).reverse
      (region.take (region.length - own.length), own ++ others)
    else ([], lines)
  for line in region do
    if let [⟨.note beside t, _⟩] := line.words then
      modify fun s => { s with statics := s.statics.append (.note beside t .done) }
    else
      let mark := (← get).holes.length
      match ← fileLine language forms line with
      | some (x, made) => filed x made
      | none => if (← get).holes.length == mark then askAt (placeOf line.words) (wordsOf (line.words.take 24))
  -- the heads come first, since a function can call one after it
  let rec parts : Nat → List Line → List (List Line × Line × List Line) × List Line
    | 0, lines => ([], lines)
    | n + 1, lines =>
      let (before, code) := lines.span fun l => l.note && l.margin == 0
      match code with
      | ⟨0, ⟨.name "def", at_⟩ :: words⟩ :: rest =>
        let (body, after) := deeper 0 rest
        let (others, last) := parts n after
        ((before, ⟨0, ⟨.name "def", at_⟩ :: words⟩, body) :: others, last)
      | _ => ([], lines)
  let (functions, main) := parts lines.length lines
  let mut heads := []
  for (before, line, body) in functions do
    match headPython forms line body with
    | none => askAt (placeOf line.words) (wordsOf (line.words.take 24))
    | some f =>
      let f := { f with notes := before.filterMap fun l => match l.words with | [⟨.note _ t, _⟩] => some t | _ => none }
      if !fair f.name || inLibrary f.name then
        askAt (placeOf line.words) s!"{f.name}, which is no name of a function in each language"
      if (← get).functions.any (·.name == f.name) then askAt (placeOf line.words) s!"a second function {f.name}"
      entered f
      if body.any fun l => l.words.any (·.token == .name "yield") then
        if !chaining then askAt (placeOf line.words) s!"{f.name}, a chain that nothing runs"
        modify fun s => { s with chains := f.name :: s.chains }
      heads := heads ++ [(f, line, body)]
  let mut made := []
  for (f, line, body) in heads do
    -- the line that makes a chain of a function with no other call in it
    let (before, code) := body.span (·.note)
    -- the variables of the file that the function changes
    let (globals, code) : Option (List String) × List Line := match code with
      | ⟨_, ⟨.name "global", _⟩ :: words⟩ :: rest =>
        (some ((pieces "," words).map fun one => match one with | [⟨.name x, _⟩] => x | _ => ""), rest)
      | code => (none, code)
    let named := globals.getD []
    let shared := (← get).shared
    if named.any (!shared.contains ·) then askAt (placeOf line.words) s!"a global of {f.name} that the file does not make before it"
    modify ({ · with foreign := shared.filter (!named.contains ·) })
    let body := if globals.isSome then before ++ code else body
    let body := match code with
      | ⟨_, [⟨.name "yield", _⟩, ⟨.name "from", _⟩, ⟨.mark "(", _⟩, ⟨.mark ")", _⟩]⟩ :: rest => before ++ rest
      | _ => body
    if !code.any (!·.note) then askAt (placeOf line.words) (wordsOf line.words)
    let whole ← bodied (placeOf line.words) f (blockPython language forms false body)
    entered whole
    made := made ++ [whole]
  modify ({ · with lifted := [], stale := [], bound := [], marks := [], foreign := [] })
  let main ← blockPython language forms false main
  return ⟨made, settled false main, top, settled false (← get).statics⟩

/-! ### What both languages ask of a whole source -/

/-- Each variable that a statement gives a value while its own expression changes it too, and each clash in an expression. -/
partial def Program.clashes (p : Program) : List String :=
  let own := match p with
    | .set _ x e _ | .bind _ x e _ | .update _ x e _ => (Expr.changed e).filter (· == x)
    | _ => []
  let inner := match p with
    | .branch _ yes no _ => Program.clashes yes ++ Program.clashes no
    | .loop _ body _ => Program.clashes body
    | .for_ first _ step body _ => Program.clashes first ++ Program.clashes step ++ Program.clashes body
    | _ => []
  match Program.split p with
  | some (_, rest) => own ++ inner ++ Program.clashes rest
  | none => []

/-- 1 where a program does what a caller sees past its answer. That is an output, an end of the run, or a store in one
of the caller's arrays. -/
def Program.shows (arrays : List String) : Program → Bool
  | .out .. | .text .. | .quit .. | .abort _ => true
  | .done => false
  | .store _ x _ _ rest => arrays.contains x || Program.shows arrays rest
  | .clear _ x _ rest => arrays.contains x || Program.shows arrays rest
  | .branch _ yes no rest => Program.shows arrays yes || Program.shows arrays no || Program.shows arrays rest
  | .loop _ body rest => Program.shows arrays body || Program.shows arrays rest
  | .for_ first _ step body rest => Program.shows arrays first || Program.shows arrays step || Program.shows arrays body || Program.shows arrays rest
  | .set _ _ _ rest | .update _ _ _ rest | .act _ _ rest | .ret _ rest | .leave rest | .stop rest | .next rest
  | .array _ _ _ _ rest | .declare _ _ rest | .bind _ _ _ rest | .marks _ rest | .note _ _ rest => Program.shows arrays rest

/-- `found` with each function that calls one of it, until no more come. -/
partial def callers (calls : List (String × List String)) (found : Std.HashSet String) : Std.HashSet String :=
  let more := calls.foldl (fun found (f, gs) => if !found.contains f && gs.any found.contains then found.insert f else found) found
  if more.size == found.size then found else callers calls more

/-- The functions that a caller sees past their answers, and those that call one. -/
def writers (source : Source) : Std.HashSet String :=
  let direct := (source.functions.filter fun f => Program.shows ((f.parameters.filter (·.array)).map (·.name) ++ source.statics.makes) f.body ||
    (Program.changes f.body).any source.shares).map (·.name)
  callers (source.functions.map fun f => (f.name, Program.calls f.body)) (Std.HashSet.ofList direct)

/-- 1 where the value of the expression can depend on what a call does. -/
def Expr.touched (shared : List String) : Expr → Bool
  | .assign _ x e => shared.contains x || Expr.touched shared e
  | .post _ _ x | .var _ x => shared.contains x
  | .call .. | .at_ .. => true
  | .num .. | .none | .ref .. | .length _ => false
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r | .arg l r => Expr.touched shared l || Expr.touched shared r
  | .un _ _ l | .cast _ l | .unless l => Expr.touched shared l
  | .pick _ t a b => Expr.touched shared t || Expr.touched shared a || Expr.touched shared b

/-- 1 where one side of an operator holds a call of `writers`, and the other side can depend on it. So it is where
one side changes a variable of `shared`, and the other side holds a call. -/
def Expr.mixed (shared : List String) (writers : Std.HashSet String) : Expr → Bool
  | .assign _ _ e => Expr.mixed shared writers e
  | .post .. => false
  | .bin _ _ l r | .cmp _ _ l r | .arg l r =>
    let writes := fun (e : Expr) => (Expr.calls e).any writers.contains
    let changes := fun (e : Expr) => (Expr.changed e).any shared.contains
    (changes l && !(Expr.calls r).isEmpty) || (changes r && !(Expr.calls l).isEmpty) ||
      (writes l && Expr.touched shared r) || (Expr.touched shared l && writes r) || Expr.mixed shared writers l || Expr.mixed shared writers r
  | .both l r | .either l r => Expr.mixed shared writers l || Expr.mixed shared writers r
  | .un _ _ l | .cast _ l | .unless l | .at_ _ _ l | .call _ _ l => Expr.mixed shared writers l
  | .pick _ t a b => Expr.mixed shared writers t || Expr.mixed shared writers a || Expr.mixed shared writers b
  | .var .. | .num .. | .none | .ref .. | .length _ => false

/-- The questions of a whole source. C does not give the order of two calls in one expression, and Python does. The
two runs thus differ where one of the calls does more than give its answer. An author can mean the order from left to right.
An assignment still has none there, since its two sides are not the two sides of an operator. -/
def unordered (left : Bool) (source : Source) : List String :=
  let writers := writers source
  let programs := source.statics :: source.main :: source.functions.map (·.body)
  let parts := programs.flatMap fun p => (if left then assigning p else Program.parts p)
  let mixed := parts.filter fun part => Expr.mixed (source.shared.map (·.1)) writers part.2
  (mixed.map fun part => s!"two calls in one expression where one does more than answer: {", ".intercalate (Expr.calls part.2)}") ++
    ((programs.flatMap Program.clashes ++ parts.flatMap fun part => Expr.clashes part.2).eraseDups.map
      fun x => s!"{x}, which one expression changes and reads with no order in C")
where
  /-- The parts of each statement that gives a value to a place which another part of it can change. -/
  assigning (p : Program) : List (Option String × Expr) :=
    (Program.parts p).filter fun part => match part.2 with | .arg _ (.arg _ .none) => part.1.isNone | _ => false

/-- The questions of a whole source that need no order. A name belongs to one thing alone. -/
def whole (source : Source) : List String :=
  let programs := source.statics :: source.main :: source.functions.map (·.body)
  let names := source.functions.map (·.name)
  let variables := source.shared.map (·.1) ++ source.statics.makes ++ source.main.sets.map (·.1) ++ source.functions.flatMap (fun f => f.parameters.map (·.name) ++ f.body.sets.map (·.1))
  let absent := (programs.flatMap Program.calls).eraseDups.filter fun f => !names.contains f
  (absent.map fun f => s!"the function {f}, which the source declares and does not hold") ++
    ((variables.eraseDups.filter names.contains).map fun x => s!"{x}, which is a variable and a function") ++
    -- Python reads the encoding of a source from its first two lines
    (((source.notes ++ source.functions.flatMap (·.notes) ++ leading source.main).take 2).filter fun t =>
      (!t.block || t.text.contains '\\') && ((t.text.splitOn "coding:").length != 1 || (t.text.splitOn "coding=").length != 1)).map
        fun t => s!"the comment {t.text}, which Python reads as its encoding"
where
  leading : Program → List Remark
    | .note _ t rest => t :: leading rest
    | _ => []

/-- The program of a source, or each question that the source has. -/
def read (language : Language) (text : String) : Except (List String) Source :=
  let forms := formsOf language
  let act : Read Source :=
    if language.layout.block then sourcePython language forms text
    else do
      let (code, notes) := parted forms.remarks 1 true 0 false (spliced 0 (text.replace "\r" "").toList)
      modify ({ · with rest := tokensOf false (String.ofList code), notes := notes })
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
  let suffix := match t with | .word => "u" | .int => "" | .wide => "ull" | .long => "ll"
  let number := fun (t : Ty) (n : Nat) => Raw.num n (!t.signed) (toString n ++ suffix)
  if !t.signed || 0 ≤ n then number t n.toNat
  -- C has no number for the lowest value of a signed type
  else if n == -(2 ^ (t.places - 1)) then .un (castMark t) (.num (-n).toNat true (toString (-n).toNat ++ (if t == .int then "u" else "ull")))
  else .un "-" (number t (-n).toNat)

def gapsOf (left right : Raw) (gap : String) : Raw := if gap == "left" then left else right

/-- The sign that C has for the value of `x` after a step of 1. -/
def oneStep (t : Ty) (x : String) : Expr → Option String
  | .bin op u (.var _ y) (.num _ 1) => if u == t && y == x then (if op == .add then some "++" else if op == .sub then some "--" else none) else none
  | _ => none

/-- An expression in the canonical forms of C. -/
partial def rawC (forms : Forms) : Expr → Raw
  | .var _ x => .name x
  | .num t n => numberC t n
  | .bin op t left right =>
    (forms.bin t op).fill (gapsOf (rawC forms left) (rawC forms right))
  | .un op t left => (forms.un t op).fill fun _ => rawC forms left
  | .cast t left =>
    -- in the flavor of an author whose sums wrap, a plain sum is that
    match if forms.wraps then wrapOf (.cast t left) else none, left with
    | some (op, l, r), _ => (forms.bin t op).fill (gapsOf (rawC forms l) (rawC forms r))
    | none, .un .neg u (.cast v a) =>
      if forms.wraps && t.signed && a.type == t && u == t.plain && v == u then (forms.un t .neg).fill fun _ => rawC forms a
      else (forms.to t).fill fun _ => rawC forms left
    | none, _ => (forms.to t).fill fun _ => rawC forms left
  | .cmp op _ left right => ((forms.cmps.lookup op).getD default).fill (gapsOf (rawC forms left) (rawC forms right))
  | .unless left => forms.zero.fill fun _ => rawC forms left
  | .both left right => .bin "&&" (rawC forms left) (rawC forms right)
  | .either left right => .bin "||" (rawC forms left) (rawC forms right)
  | .pick _ test yes no => .pick false (rawC forms test) (rawC forms yes) (rawC forms no)
  | .call _ f args => .call f (rawC forms args)
  | .at_ _ x i => .at_ x (stripped i (rawC forms i))
  | .ref _ x => .name x
  | .length x => .bin "/" (.call "sizeof" (.arg (.name x) .none)) (.call "sizeof" (.arg (.at_ x (.arg (.num 0 false "0") .none)) .none))
  | .assign t x e =>
    let raw := rawC forms e
    let plain := match if forms.wraps then wrapOf e else none with | some (op, l, r) => .bin op t l r | none => e
    match oneStep t x plain with | some sign => .un sign (.name x) | none => .bin "= as a value" (.name x) raw
  | .post op _ x => .bin beforeMark (.name x) (.name (if op == .add then "+" else "-"))
  | .arg first rest => .arg (rawC forms first) (rawC forms rest)
  | .none => .none
where
  /-- The indexes as C holds them, each with no text for the change of its type. -/
  stripped : Expr → Raw → Raw
    | .arg first rest, .arg raw more => .arg (rawC.placed_ first raw) (stripped rest more)
    | _, raw => raw
  /-- An index or a size as C holds it. Its place gives it its type, and so the cast has no text. -/
  placed_ (i : Expr) (raw : Raw) : Raw := match i, raw with
    | .num _ n, _ => if n < 2147483648 then numberC .int n else raw
    | .cast _ _, .un _ raw => raw
    | _, _ => raw

/-- 1 where the text of a value in Python does not show its type. -/
def looseIn : Expr → Bool
  | .at_ .. | .ref .. | .assign .. | .post .. | .length _ => false
  | .num .. => true
  | .cast _ e => condition e
  | e => condition e

/-- The type that the reader gives a value of Python with nothing around it. -/
def usualIn : Expr → Ty
  | .num _ n => naturalType n
  | .cast t e => if condition e then .int else t
  | e => e.type

/-- A call of Python. One of a chain hands the call back from another chain, and else the loop runs it. -/
def callRaw (forms : Forms) (f : String) (args : Raw) : Raw :=
  if !forms.chains.contains f then .call f args
  else if forms.inChain then .un "yield" (.call f args) else .call "chain" (.arg (.call f args) .none)

mutual

/-- An expression in the canonical forms of Python. The place of a loose value gives its type. -/
partial def rawPython (forms : Forms) : Expr → Raw
  | .at_ _ x i => .at_ x (rawPython forms i)
  | .ref _ x => .name x
  | .length x => .un "length" (.name x)
  | .var _ x => .name x
  | .assign _ x e => .bin ":=" (.name x) (rawPython forms e)
  | .post op t x => .bin beforeMark (.name x) (rawPython forms (.bin op t (.var t x) (.num t 1)))
  | .num _ n => if n < 0 then .un "-" (.num (-n).toNat true (toString (-n).toNat)) else .num n.toNat true (toString n.toNat)
  | .bin op t left right =>
    let same := (forms.alike t op).length != 1
    -- a number that is the ones of 32 places reads as the mask of a word, and so it has its type with it
    let mask := op == .bitand && t.places == 64 && (match right with | .num _ n => n == 4294967295 | _ => false)
    -- a number under the ones of its own type reads as a number with its type, and so it has that type twice
    let whole := op == .bitand && !t.signed && looseIn left && (match right with | .num _ n => n == 2 ^ t.places - 1 | _ => false)
    let (l, r) := if op.shifts then ((if same then alone forms left else rawPython forms left), countRaw forms t right)
      else if mask then (rawPython forms left, anchored forms right)
      else if whole then (anchored forms left, rawPython forms right)
      else if same then pair forms t left right else (rawPython forms left, rawPython forms right)
    (forms.bin t op).fill (gapsOf l r)
  -- a number or a comparison under `~` is a signed word there, and one of another type has its type with it
  | .un op t left => (forms.un t op).fill fun _ => if op == .not && t != .int && looseIn left then anchored forms left else rawPython forms left
  | .cast t left =>
    if condition left then .un "int" (testRaw forms left)
    else if !t.signed then (forms.to t).fill fun _ => rawPython forms left
    else
      let mark : Bin → String := fun op => if op == .add then "+" else if op == .sub then "-" else "*"
      match wrapOf (.cast t left), left with
      | some (op, l, r), _ => (forms.to t).fill fun _ => .bin (mark op) (rawPython forms l) (rawPython forms r)
      | none, .un .neg u (.cast v a) =>
        (forms.to t).fill fun _ => if a.type == t && u == t.plain && v == u then .un "-" (rawPython forms a) else rawPython forms left
      | none, _ => (forms.to t).fill fun _ => rawPython forms left
  | .pick t test yes no =>
    let (a, b) := pair forms t yes no
    .pick true (testRaw forms test) a b
  | .call _ f args => callRaw forms f (rawPython forms args)
  | .arg first rest => .arg (rawPython forms first) (rawPython forms rest)
  | .none => .none
  | e => .un "int" (testRaw forms e)

/-- The count of a shift on the type `t`, with its check where some input can make it the places of the type or more. -/
partial def countRaw (forms : Forms) (t : Ty) (count : Expr) : Raw :=
  if below t.places count then rawPython forms count else .un (countMark t) (alone forms count)

/-- A value whose place gives it no type. -/
partial def alone (forms : Forms) (e : Expr) : Raw :=
  if looseIn e && usualIn e != e.type then anchored forms e else rawPython forms e

/-- A loose value with its type. -/
partial def anchored (forms : Forms) (e : Expr) : Raw :=
  (forms.to e.type).fill fun _ => rawPython forms e

/-- Two values of one type. Where both are loose, one of them takes its type with it. -/
partial def pair (forms : Forms) (t : Ty) (l r : Expr) : Raw × Raw :=
  let usual := jointType (usualIn l) (usualIn r)
  if looseIn l && looseIn r && usual != t then
    let first := t.signed || (match l with | .num .. => false | _ => true)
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

/-- How deep an expression goes. -/
def Expr.height : Expr → Nat
  | .var .. | .num .. | .none | .ref .. | .post .. | .length _ => 0
  | .assign _ _ e => Expr.height e + 1
  | .bin _ _ l r | .cmp _ _ l r | .both l r | .either l r => max (Expr.height l) (Expr.height r) + 1
  | .arg l r => max (Expr.height l) (Expr.height r)
  | .un _ _ l | .cast _ l | .unless l | .at_ _ _ l | .call _ _ l => Expr.height l + 1
  | .pick _ t a b => max (Expr.height t) (max (Expr.height a) (Expr.height b)) + 1

/-- An expression as a chain, along its deeper sides. -/
partial def linked (forms : Forms) (e : Expr) : Raw :=
  let part := fun (e : Expr) => if Expr.height e > 30 then linked forms e else alone forms e
  let step := fun (word : String) (shift : Bool) (l r : Expr) =>
    if shift then Raw.bin ("." ++ word) (linked forms l) (if below l.type.places r then part r else .un (countMark l.type) (part r))
    else if Expr.height l ≥ Expr.height r then Raw.bin ("." ++ word) (linked forms l) (part r)
    else Raw.bin (".r_" ++ word) (linked forms r) (part l)
  match e with
  | .bin op _ l r => step op.word op.shifts l r
  | .cmp op _ l r => step op.word false l r
  | .un op _ l => .un ("." ++ linkName op.word) (linked forms l)
  | .unless l => .un ".unless" (linked forms l)
  | .cast t l => .un ("." ++ linkCast t) (linked forms l)
  | e => .un (className e.type) (alone forms e)

/-- An expression of Python: its plain form, and a chain where the plain form is deeper than Python reads. -/
def unbroken (forms : Forms) (e : Expr) (plain : Raw) : Raw :=
  if Expr.height e ≤ 15 then plain
  else if nested (tokensOf true plain.shown) ≤ 150 then plain else linked forms e

/-- What the writer needs of a language, and each array of the function with the number of its sizes. `marks` holds the words
of the declaration that comes next, and `shared` the variables outside the functions. -/
structure Writer where
  language : Language
  forms : Forms
  arrays : List (String × Nat) := []
  marks : List String := []
  shared : List String := []

def Writer.block (w : Writer) : Bool := w.language.layout.block
def Writer.value (w : Writer) (e : Expr) : Raw := if w.block then unbroken w.forms e (rawPython w.forms e) else rawC w.forms e
def Writer.single (w : Writer) (e : Expr) : Raw := if w.block then unbroken w.forms e (alone w.forms e) else rawC w.forms e
def Writer.test (w : Writer) (e : Expr) : String := (if w.block then unbroken w.forms e (testRaw w.forms e) else rawC w.forms e).shown
/-- The indexes of an element. -/
def Writer.place (w : Writer) (e : Expr) : String :=
  String.join ((argumentsOf e).map fun i => "[" ++ (if w.block then w.value i else rawC.placed_ i (rawC w.forms i)).shown ++ "]")

/-- The type of a Python array with its sizes, the last one of C first. A size that is no constant stops at 0. -/
def Writer.sizes (w : Writer) (sizes : Expr) : String :=
  String.join ((argumentsOf sizes).reverse.map fun size =>
    " * " ++ (if (constant size).isSome then (w.value size).shown else "(" ++ (w.value size).side ++ " or None)"))

/-- The first values of an array with the constant sizes `rows` after its first one, with a group for each row. -/
partial def Writer.grouped (w : Writer) (rows : List Nat) (values : List String) : String :=
  match rows with
  | [] => ", ".intercalate values
  | _ :: inner =>
    let row := rows.foldl (· * ·) 1
    let rec groups : Nat → List String → List (List String)
      | 0, _ => []
      | n + 1, values => if values.isEmpty then [] else values.take row :: groups n (values.drop row)
    ", ".intercalate ((groups values.length values).map fun group =>
      if !w.block then "{" ++ w.grouped inner group ++ "}"
      -- Python reads one value in parentheses as the value, and a comma after it makes a group
      else "(" ++ w.grouped inner group ++ (if inner.isEmpty && group.length != 1 then ")" else ",)"))

def Writer.stop (w : Writer) : String := if w.block then "" else ";"

/-- The statement that gives `x` its first value. -/
def Writer.declares (w : Writer) (t : Ty) (x value : String) : String :=
  if !w.block then typeWord w.language t ++ " " ++ x ++ " = " ++ value ++ ";"
  else if t != .word then x ++ ": " ++ typeWord w.language t ++ " = " ++ value else x ++ " = " ++ value

/-- A comment with the signs of its language. Where a comment with a sign at each end is a statement, it needs lines of its
own. At the end of a line it stands behind the sign of a line, and so does one whose text those signs would change. -/
def noteLine (r : Remarks) (beside : Bool) (margin : String) (n : Remark) : String :=
  let (line, open_, close) := (String.ofList r.line, String.ofList r.open_, String.ofList r.close)
  let start := n.text.toList.dropWhile fun c => c == ' ' || c == '\t'
  let kept := !n.text.contains '\\' && (n.text.splitOn close).length == 1 && n.text.toList.getLast? != r.close.head?
  if n.block then
    if !r.own || (!beside && kept) then open_ ++ n.text ++ close
    else
      let lines := n.text.splitOn "\n"
      let lines := lines.zipIdx 1 |>.map fun (one, at_) => if at_ != lines.length && seemsClosed r one then one ++ " " ++ line else one
      line ++ " " ++ open_ ++ ("\n" ++ margin ++ line).intercalate lines ++ close
  else if r.own && (r.open_.isPrefixOf start || r.line.isPrefixOf start) then line ++ " " ++ line ++ n.text
  else line ++ n.text

/-- The sign before a comment that belongs at the end of the line before it. -/
def besideSign : Char := Char.ofNat 1

/-- The lines with each comment that has the sign put at the end of the line before it. -/
def joinedLines (block : Bool) (lines : List String) : List String :=
  (lines.foldl (fun (made : List String) line =>
    match line.toList, made with
    | c :: rest, last :: before => if c == besideSign then (last ++ (if block then "  " else " ") ++ String.ofList rest) :: before else line :: made
    | _, _ => line :: made) []).reverse

/-- 1 where some line is no comment. -/
def codeIn (r : Remarks) (lines : List String) : Bool := lines.any fun line =>
  let line := line.toList.dropWhile (· == ' ')
  !line.isEmpty && line.head? != some besideSign && !r.line.isPrefixOf line && !r.open_.isPrefixOf line

/-- The word of the language for a bridge word of a declaration. -/
def Writer.says (w : Writer) (mark : String) : String := (w.forms.said.lookup mark).getD ""

/-- The type of a declaration with its words. -/
def Writer.typed (w : Writer) (marks : List String) (type : String) : String :=
  if marks.isEmpty then type
  else if w.block then "typing.Annotated[" ++ type ++ String.join (marks.map (", " ++ w.says ·)) ++ "]"
  else String.join ((marks.filter (· != "address_constant")).map (w.says · ++ " ")) ++ type

/-- The lines of a program after the margin `margin`. `known` holds the variables that the function declared before it.
The answer holds them after it too. -/
partial def linesFrom (w : Writer) (margin : String) : Program → List String → List String × List String
  | .done, known => ([], known)
  | .set t x e rest, known =>
    let fresh := !known.contains x
    -- a first value of Python with no note gives its own type
    let value := (if w.block && fresh && t == .word then w.single e else w.value e).shown
    let line := if fresh then w.declares t x value else x ++ " = " ++ value ++ w.stop
    one line rest (x :: known)
  | .marks ws rest, known =>
    let row := ws.findSome? fun mark => w.language.dirty.find? fun d => d.key != "" && flavorMark d.key == mark
    match row, row.bind fun row => formOf w.language row.key, Program.split rest with
    | some row, some own, some (one, more) =>
      -- the statement in the form of its author
      let (lines, known) := linesFrom { w with marks := [] } "" one known
      let line := lines.headD ""
      let said := match startsAs w.forms.syntax_ (bare (tokensOf w.block row.form)) (tokensOf w.block line) {} with
        | some (gaps, []) => fillForm own gaps
        | _ => line
      let (others, after) := linesFrom { w with marks := [] } margin more known
      ((margin ++ said) :: others, after)
    | _, _, _ => linesFrom { w with marks := ws } margin rest known
  | .note b t rest, known =>
    let (lines, after) := linesFrom { w with marks := [] } margin rest known
    ((if b then String.singleton besideSign ++ noteLine w.forms.remarks true margin t else margin ++ noteLine w.forms.remarks false margin t) :: lines, after)
  | .bind t x e rest, known =>
    let type := w.typed w.marks (typeWord w.language t)
    let value := (w.value e).shown
    one (if w.block then x ++ ": " ++ type ++ " = " ++ value else type ++ " " ++ x ++ " = " ++ value ++ ";") rest (x :: known)
  | .declare t x rest, known =>
    let type := w.typed w.marks (typeWord w.language t)
    one (if w.block then x ++ ": " ++ type else type ++ " " ++ x ++ ";") rest (x :: known)
  | .update op x e rest, known =>
    let value := if !op.shifts then w.value e
      else if !w.block || below 32 e then w.single e else .un (countMark .word) (w.single e)
    one (fillForm ((w.forms.updates.lookup op).getD "") { names := [("left", x)], raws := [("right", value)] }) rest known
  | .out e rest, known =>
    -- the form of C on 64 places takes a long long, which is another type than int64_t on some systems
    let raw := if w.block || e.type.places != 64 then w.single e else .un (if e.type.signed then "(long long)" else "(unsigned long long)") (w.single e)
    one (fillForm (w.language.layout.shows e.type) { raws := [("right", raw)] }) rest known
  | .text t rest, known => one (fillForm (rowOf w.language "out").probe { text := t }) rest known
  | .act f args rest, known =>
    let call := if w.block then callRaw w.forms f (rawPython w.forms args) else .call f (rawC w.forms args)
    -- a call that is a whole statement has no parentheses around it
    let shown := match call with | .un "yield" call => "yield " ++ call.shown | call => call.shown
    one (shown ++ w.stop) rest known
  | .ret e rest, known => one ("return " ++ (w.value e).shown ++ w.stop) rest known
  | .leave rest, known => one ("return" ++ w.stop) rest known
  | .stop rest, known => one ("break" ++ w.stop) rest known
  | .next rest, known => one ("continue" ++ w.stop) rest known
  | .quit e rest, known => one ((if w.block then "sys.exit(" else "exit(") ++ (w.value e).shown ++ ")" ++ w.stop) rest known
  | .abort rest, known => one (if w.block then "os.abort()" else "abort();") rest known
  | .store _ x i e rest, known => one (x ++ w.place i ++ " = " ++ (w.value e).shown ++ w.stop) rest known
  | .clear t x byte rest, known =>
    let depth := ((w.arrays.find? (·.1 == x)).map (·.2)).getD 1
    one (if w.block then fillLine x (spread t byte) depth else s!"memset({x}, {byte}, sizeof({x}));") rest known
  | .array t x sizes .none (.clear u y 0 rest), known =>
    let word := typeWord w.language t
    let mark := if w.marks.isEmpty then "" else ": " ++ w.typed w.marks ("ctypes.Array[" ++ word ++ "]")
    if w.block && x == y && t == u then one (x ++ mark ++ " = (" ++ word ++ w.sizes sizes ++ ")()") rest known
    else
      let depth := (argumentsOf sizes).length
      let first := if w.block then x ++ ": " ++ w.typed w.marks ("ctypes.Array[" ++ word ++ "]") ++ " = (ctypes.py_object" ++ w.sizes sizes ++ ")()"
        else unsetC w (w.typed w.marks word) x sizes
      let (lines, after) := linesFrom { w with marks := [] } margin rest known
      let depthOf := if x == y then depth else ((w.arrays.find? (·.1 == y)).map (·.2)).getD 1
      let second := if w.block then fillLine y (spread u 0) depthOf else s!"memset({y}, 0, sizeof({y}));"
      ((margin ++ first) :: (margin ++ second) :: lines, after)
  | .array t x sizes first rest, known =>
    let word := typeWord w.language t
    let rows := ((argumentsOf sizes).drop 1).map fun size => (constant size).getD 1
    let values := w.grouped rows ((argumentsOf first).map fun e => (w.value e).shown)
    let line := match w.block, first with
      | true, .none => x ++ ": " ++ w.typed w.marks ("ctypes.Array[" ++ word ++ "]") ++ " = (ctypes.py_object" ++ w.sizes sizes ++ ")()"
      | true, _ => x ++ (if w.marks.isEmpty then "" else ": " ++ w.typed w.marks ("ctypes.Array[" ++ word ++ "]")) ++
          " = (" ++ word ++ w.sizes sizes ++ ")(" ++ values ++ ")"
      | false, .none => unsetC w (w.typed w.marks word) x sizes
      | false, _ => w.typed w.marks word ++ " " ++ x ++ w.place sizes ++ " = {" ++ values ++ "};"
    one line rest known
  | .branch t yes no rest, known =>
    -- what a block declares ends with it
    let (first, _) := linesFrom w (margin ++ "    ") yes known
    let (second, _) := linesFrom w (margin ++ "    ") no known
    let (lines, after) := linesFrom w margin rest known
    let filled := fun lines => if codeIn w.forms.remarks lines then lines else lines ++ [margin ++ "    pass"]
    let whole := if t = .none then
        if w.block then [margin ++ "if True:"] ++ filled first else [margin ++ "{"] ++ first ++ [margin ++ "}"]
      else if w.block then
        [margin ++ "if " ++ w.test t ++ ":"] ++ filled first ++ (if no = .done then [] else [margin ++ "else:"] ++ filled second)
      else
        [margin ++ "if (" ++ w.test t ++ ")", margin ++ "{"] ++ first ++ [margin ++ "}"] ++
          (if no = .done then [] else [margin ++ "else", margin ++ "{"] ++ second ++ [margin ++ "}"])
    (whole ++ lines, after)
  | .for_ first t step body rest, known =>
    let deeper := margin ++ "    "
    let (lines, after) := linesFrom w margin rest known
    -- the variables of the loop have their declaration in its first part
    let rec bound_ : Program → List String
      | .bind _ x _ rest => x :: bound_ rest
      | .marks _ rest => bound_ rest
      | _ => []
    let known := bound_ first ++ known
    let whole := if w.block then
        match rangeOf w.shared first t step body with
        | some (type, x, start, last) =>
          let (inner, _) := linesFrom w deeper body known
          let last := (w.value last).shown
          let range := match start with | .num _ 0 => last | _ => (w.value start).shown ++ ", " ++ last
          [margin ++ x ++ ": " ++ typeWord w.language type, margin ++ "for " ++ x ++ " in range(" ++ range ++ "):"] ++
            (if codeIn w.forms.remarks inner then inner else inner ++ [deeper ++ "pass"])
        | none =>
          let (starts, _) := linesFrom w margin first known
          let (inner, _) := linesFrom w deeper (withStep step body) known
          let (steps, _) := linesFrom w deeper step known
          [margin ++ noteOfTurn w.forms 0] ++ starts ++ [margin ++ "while " ++ (if t = .none then "True" else w.test t) ++ ":"] ++ inner ++
            [deeper ++ noteOfTurn w.forms 1] ++ steps
      else
        -- the parts of the header, each a statement with no semicolon
        let part := fun (p : Program) (at_ : Nat) =>
          let line := match p with
            | .bind _ x e .done => if at_ == 0 then "" else x ++ " = " ++ (w.value e).shown
            | _ => ""
          if line != "" then line else String.ofList (((linesFrom w "" p known).1.headD "").toList.dropLast)
        let parts := fun (p : Program) => ", ".intercalate ((singles p).zipIdx.map fun (one, at_) => part one at_)
        let after := fun (text : String) => if text == "" then "" else " " ++ text
        let header := "for (" ++ parts first ++ ";" ++ after (if t = .none then "" else w.test t) ++ ";" ++ after (parts step) ++ ")"
        [margin ++ header, margin ++ "{"] ++ (linesFrom w deeper body known).1 ++ [margin ++ "}"]
    (whole ++ lines, after)
  | .loop t body rest, known =>
    let (first, _) := linesFrom w (margin ++ "    ") body known
    let (lines, after) := linesFrom w margin rest known
    let whole := if w.block then
        [margin ++ "while " ++ w.test t ++ ":"] ++ (if codeIn w.forms.remarks first then first else first ++ [margin ++ "    pass"])
      else [margin ++ "while (" ++ w.test t ++ ")", margin ++ "{"] ++ first ++ [margin ++ "}"]
    (whole ++ lines, after)
where
  one (line : String) (rest : Program) (known : List String) : List String × List String :=
    let (lines, after) := linesFrom { w with marks := [] } margin rest known
    ((margin ++ line) :: lines, after)
  unsetC (w : Writer) (word x : String) (sizes : Expr) : String := word ++ " " ++ x ++ w.place sizes ++ ";"

/-- Each array that a program makes, with the number of its sizes. -/
def Program.arrays : Program → List (String × Nat)
  | .done => []
  | .array _ x sizes _ rest => (x, (argumentsOf sizes).length) :: Program.arrays rest
  | .branch _ yes no rest => Program.arrays yes ++ Program.arrays no ++ Program.arrays rest
  | .loop _ body rest | .for_ _ _ _ body rest => Program.arrays body ++ Program.arrays rest
  | .set _ _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest | .ret _ rest | .leave rest | .stop rest
  | .next rest | .store _ _ _ _ rest | .clear _ _ _ rest | .quit _ rest | .abort rest | .declare _ _ rest
  | .bind _ _ _ rest | .marks _ rest | .note _ _ rest => Program.arrays rest

/-- The head of a function. -/
def Writer.heads (w : Writer) (f : Function) : String :=
  let word := typeWord w.language
  if w.block then
    let parameters := f.parameters.map fun p =>
      let times := fun (sizes : List Nat) => word p.type ++ String.join (sizes.reverse.map (s!" * {·}"))
      let type := if !p.array then word p.type else match p.shape with
        | .pointer => "ctypes.POINTER(" ++ times p.rows ++ ")"
        | .bare => "ctypes.Array[" ++ times p.rows ++ "]"
        | .sized first => times (first :: p.rows)
      if p.array || p.type != .word || !p.marks.isEmpty then p.name ++ ": " ++ w.typed p.marks type else p.name
    let answer := match f.answer with
      | some t => if t == .word && f.marks.isEmpty then "" else " -> " ++ w.typed f.marks (word t)
      | none => if f.marks.isEmpty then "" else " -> " ++ w.typed f.marks "None"
    "def " ++ f.name ++ "(" ++ ", ".intercalate parameters ++ ")" ++ answer ++ ":"
  else
    let parameters := if f.parameters.isEmpty then ["void"] else f.parameters.map fun p =>
      let star := if p.marks.contains "address_constant" then w.says "address_constant" ++ " " else "*"
      let rows := String.join (p.rows.map (s!"[{·}]"))
      w.typed p.marks (word p.type) ++ " " ++ (if !p.array then p.name else match p.shape with
        | .bare => p.name ++ "[]" ++ rows
        | .sized first => p.name ++ s!"[{first}]" ++ rows
        | .pointer => if p.rows.isEmpty then star ++ p.name else "(*" ++ p.name ++ ")" ++ rows)
    w.typed f.marks (match f.answer with | some t => word t | none => "void") ++ " " ++ f.name ++ "(" ++ ", ".intercalate parameters ++ ")"

/-- 1 where a function calls one that comes after it, which C asks a declaration for. -/
def ahead : List Function → Bool
  | [] => false
  | f :: rest => (Program.calls f.body).any (fun name => rest.any (·.name == name)) || ahead rest

/-- The calls among functions with each function taken off that calls none of the others, until each one left calls one.
`depth` holds the longest row of calls below each function that is off. -/
partial def peeled (calls : List (String × List String)) (depth : Std.HashMap String Nat) : List (String × List String) × Std.HashMap String Nat :=
  let (left, depth) := calls.foldl (fun (left, depth) (f, gs) =>
    if gs.all depth.contains then (left, depth.insert f ((gs.map fun g => depth.getD g 0 + 1).foldl max 0)) else ((f, gs) :: left, depth)) ([], depth)
  if left.length == calls.length then (left.reverse, depth) else peeled left.reverse depth

/-- The functions that Python runs as a chain. A function that can call itself has no bound on its depth, and one between
two of those runs in their chain. Where the calls of a source go deeper than 400 with no such function, each one is a
chain. -/
def chainsOf (functions : List Function) : List String :=
  let own := functions.map (·.name)
  let calls := functions.map fun f => (f.name, (Program.calls f.body).eraseDups.filter fun g => own.contains g)
  let (left, depth) := peeled calls {}
  -- the functions left that no function left calls lead to a chain, and are none
  let rec trimmed : Nat → List (String × List String) → List (String × List String)
    | 0, left => left
    | n + 1, left =>
      let called := Std.HashSet.ofList (left.flatMap (·.2))
      let fewer := left.filter fun f => called.contains f.1
      if fewer.length == left.length then left else trimmed n fewer
  let left := (trimmed left.length left).map (·.1)
  if !left.isEmpty then left
  else if depth.fold (fun most _ n => max most n) 0 ≤ 400 then [] else own

/-- 1 where a program can come to a step that C gives no value. -/
def Program.stopping (shared : List String) : Program → Bool
  | .done => false
  | .declare .. => true
  | .set _ _ e rest | .bind _ _ e rest | .out e rest | .act _ e rest | .ret e rest | .quit e rest => !(Expr.stopping [] e).isEmpty || Program.stopping shared rest
  | .update op x e rest => !(Expr.stopping [] (.bin op .word (.var .word x) e)).isEmpty || Program.stopping shared rest
  | .store .. => true
  | .array _ _ sizes first rest =>
    first == .none || (argumentsOf sizes).any (fun size => (constant size).isNone) || !(Expr.stopping [] first).isEmpty || Program.stopping shared rest
  | .branch t yes no rest => !(Expr.stopping [] t).isEmpty || Program.stopping shared yes || Program.stopping shared no || Program.stopping shared rest
  | .loop t body rest => !(Expr.stopping [] t).isEmpty || Program.stopping shared body || Program.stopping shared rest
  | .for_ first t step body rest =>
    -- the step of a range always fits
    Program.stopping shared first || !(Expr.stopping [] t).isEmpty || ((rangeOf shared first t step body).isNone && Program.stopping shared step) ||
      Program.stopping shared body || Program.stopping shared rest
  | .text _ rest | .leave rest | .stop rest | .next rest | .clear _ _ _ rest | .abort rest | .marks _ rest | .note _ _ rest => Program.stopping shared rest

/-- The canonical source of a program. -/
def write (language : Language) (source : Source) : String :=
  let forms := { formsOf language with chains := if language.layout.block then chainsOf source.functions else [] }
  let shared := source.shared.map (·.1)
  let made := Program.arrays source.statics
  let w : Writer := ⟨language, forms, made ++ Program.arrays source.main, [], shared⟩
  let whole := fun (lines : List String) => String.join (lines.map (· ++ "\n"))
  let body := fun (margin : String) (f : Function) =>
    let chained := forms.chains.contains f.name
    let lines := (linesFrom ⟨language, { forms with inChain := chained }, made ++ Program.arrays f.body, [], shared⟩ margin f.body (f.parameters.map (·.name) ++ shared)).1
    -- a function of Python names each variable of the file that it changes
    let changed := if w.block then ((Program.changes f.body).filter shared.contains).eraseDups else []
    let lines := if changed.isEmpty then lines else
      let (head, rest) := lines.span fun line => line.toList.head? == some besideSign
      head ++ (margin ++ "global " ++ ", ".intercalate changed) :: rest
    if chained && !(Program.calls f.body).any forms.chains.contains then
      -- a comment at the end of the head stays there
      let (head, rest) := lines.span fun line => line.toList.head? == some besideSign || line.startsWith (margin ++ "global ")
      head ++ (margin ++ "yield from ()") :: rest
    else lines
  let notes := fun (f : Function) => f.notes.map (noteLine w.forms.remarks false "")
  let top := if source.notes.isEmpty then "" else whole (source.notes.map (noteLine w.forms.remarks false "")) ++ "\n"
  let main := (linesFrom w (if w.block then "" else "    ") source.main shared).1
  let file := joinedLines w.block (linesFrom w "" source.statics []).1
  let file := if file.isEmpty then "" else whole (file ++ if w.block && source.functions.isEmpty then [noteOfFile language] else []) ++
    (if w.block && !source.functions.isEmpty then "\n\n" else "\n")
  if w.block then
    let functions := source.functions.map fun f =>
      let lines := body "    " f
      whole (notes f ++ joinedLines true (w.heads f :: if codeIn forms.remarks lines then lines else lines ++ ["    pass"])) ++ "\n\n"
    let main := if main.isEmpty && top != "" then ["pass"] else main
    let program := file ++ String.join functions ++ whole (joinedLines true main)
    let uses := fun (word : String) => (program.splitOn word).length != 1
    let wide := uses "U64(" || uses "I64(" || uses ".u64(" || uses ".i64("
    let classes := wide || uses "U32(" || uses "I32("
    let front := (if forms.chains.isEmpty then [] else [chainText]) ++ (if classes then classTexts language wide else [])
    let modules := ["ctypes", "fractions", "math", "os", "struct", "sys", "typing"].filter fun module =>
      uses (module ++ ".") || (classes && ["ctypes", "math", "struct"].contains module) || (wide && module == "fractions")
    let program := String.join (front.map (· ++ "\n\n")) ++ program
    let mark := if (source.statics :: source.main :: source.functions.map (·.body)).any (Program.stopping shared) then markText else ""
    top ++ mark ++ if modules.isEmpty then (if mark == "" then "" else "\n") ++ program
    else (if mark == "" then "" else "\n") ++ whole (modules.map ("import " ++ ·)) ++ (if source.functions.isEmpty && front.isEmpty then "\n" else "\n\n") ++ program
  else
    let functions := source.functions.map fun f => whole (notes f ++ joinedLines false (w.heads f :: "{" :: body "    " f)) ++ "}\n\n"
    let heads := if ahead source.functions then whole (source.functions.map fun f => w.heads f ++ ";") ++ "\n" else ""
    let program := file ++ heads ++ String.join functions ++ language.layout.head ++ "\n{\n" ++ whole (joinedLines false main) ++ "    return 0;\n}\n"
    let words := (source.main :: source.functions.map (·.body)).flatMap endings
    top ++ (if (program.splitOn "int32_t").length == 1 && (program.splitOn "int64_t").length == 1 then "" else "#include <stdint.h>\n") ++ "#include <stdio.h>\n" ++
      (if words.contains "stopped" then "#include <stdlib.h>\n" else "") ++ (if words.contains "cleared" then "#include <string.h>\n" else "") ++
      "\n" ++ program
where
  /-- What a program takes from the headers past the first two. -/
  endings : Program → List String
    | .done => []
    | .quit _ rest | .abort rest => "stopped" :: endings rest
    | .clear _ _ _ rest => "cleared" :: endings rest
    | .branch _ yes no rest => endings yes ++ endings no ++ endings rest
    | .loop _ body rest => endings body ++ endings rest
    | .for_ first _ step body rest => endings first ++ endings step ++ endings body ++ endings rest
    | .set _ _ _ rest | .update _ _ _ rest | .out _ rest | .text _ rest | .act _ _ rest | .ret _ rest | .leave rest | .stop rest
    | .next rest | .store _ _ _ _ rest | .array _ _ _ _ rest | .declare _ _ rest | .bind _ _ _ rest | .marks _ rest | .note _ _ rest => endings rest

/-- Each form that does not hold each of its operands once. A form that holds one twice would run a call in it twice. -/
def repeats (language : Language) : List String :=
  let forms := formsOf language
  let two := (Ty.all.flatMap forms.binsOf).map (·.2) ++ forms.cmps.map (·.2)
  let one := (Ty.all.flatMap forms.unsOf).map (·.2) ++ forms.zero :: Ty.all.map forms.to
  ((two.filter fun form => form.holds "left" != 1 || form.holds "right" != 1) ++
    (one.filter fun form => form.holds "left" != 1)).map fun form =>
      s!"{language.name}'s form {form.shown} does not hold each operand once"

/-! ## The translation -/

/-- Each refusal of the lift for the bridge words that a source uses. An operator lifts through the tables of its type. -/
def refused (crossings : List LngLift.Crossing) (source target : Language) (program : Source) : List String :=
  program.words.eraseDups.flatMap fun (t, word) =>
    if word.startsWith "flavor " then
      -- the flavor of an author has a form on each side
      [source, target].filterMap fun (language : Language) =>
        if language.dirty.any fun d => d.key != "" && flavorMark d.key == word then none
        else some s!"{language.name} has no form for the {word}"
    else
    let rows := fun (language : Language) => rowsFor language t
    match LngLift.lift crossings ((rows source).map (·.side)) ((rows target).map (·.side)) source.name target.name word with
    | .error refusals => refusals
    | .ok j => if ((rows target).getD j default).side.transpiler == word then [] else [s!"{word} lifts to another row"]

/-- 1 where an author means the order from left to right in one of the two languages. -/
def leftFirst (source target : Language) : Bool := answerOf source "order" == "left" || answerOf target "order" == "left"

/-- The source in the language of `target`, or each question and each refusal. -/
def translate (crossings : List LngLift.Crossing) (source target : Language) (text : String) : Except (List String) String :=
  match faults source ++ faults target ++ repeats source ++ repeats target ++ unpaired source target with
  | [] =>
    match read source text with
    | .error questions => .error questions
    | .ok program =>
      match unordered (leftFirst source target) program ++ whole program ++ refused crossings source target program ++ refused crossings target source program with
      | [] =>
        if program.safe && reads target (write target program) program && reads source (write source program) program then
          .ok (write target program)
        else .error [s!"the {target.name} of this source does not read back as the same program"]
      | refusals => .error refusals
  | wrong => .error wrong

end LngText
