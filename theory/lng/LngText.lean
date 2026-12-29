import LngLift

/-!
# A program as text, from one language to another

A program here writes texts to its output. Its symbols are the program itself and one output for each statement. This
module reads those symbols out of a source, lifts each one with `LngLift.lift`, and writes the target.

A language has two tables. The canonical table is its chart, `<target>_lng.tsv`. This module writes only the probe of
the chart's output row. The dirty table is `<target>_dirty.tsv`. Each row gives a defect and the canonical symbol that
it stands for.

A statement in neither table is a hole. A source with a hole gives each hole with its line, and no target.

* `read_write`: the reader gives back each text that the writer writes, for every text that a source can hold.
-/

namespace LngText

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

/-! ## The tokens of a source -/

/-- A token: a name or a number, a text, one mark, or a line that starts with `#`. -/
inductive Token
  | name (word : String)
  | text (value : String)
  | mark (c : Char)
  | line (words : String)
  deriving Inhabited, DecidableEq

/-- A token and its line, counted from 1. -/
structure Placed where
  token : Token
  place : Nat
  deriving Inhabited

def inName (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The tokens of `source` from the line `place`. A quote that does not close is a mark, which no form holds. -/
partial def tokensFrom (place : Nat) (source : List Char) : List Placed :=
  match source with
  | [] => []
  | c :: rest =>
    if c == '\n' then tokensFrom (place + 1) rest
    else if c == ' ' || c == '\t' || c == '\r' then tokensFrom place rest
    else if c == '#' then
      let (words, after) := source.span (· != '\n')
      ⟨.line (String.ofList (words.filter (fun w => w != ' ' && w != '\t' && w != '\r'))), place⟩ :: tokensFrom place after
    else if c == '"' then
      match readText rest with
      | some (text, after) => ⟨.text (String.ofList text), place⟩ :: tokensFrom place after
      | none => ⟨.mark c, place⟩ :: tokensFrom place rest
    else if inName c then
      let (word, after) := source.span inName
      ⟨.name (String.ofList word), place⟩ :: tokensFrom place after
    else ⟨.mark c, place⟩ :: tokensFrom place rest

def tokensOf (source : String) : List Placed := tokensFrom 1 source.toList

def bare (placed : List Placed) : List Token := placed.map (·.token)

/-! ## The tables -/

/-- A row of a canonical table: what the lift reads of it, its type, its probe and its expected output. -/
structure Row where
  side : LngLift.Side
  type : String
  probe : String
  expected : String
  deriving Inhabited

/-- A row of a dirty table: the defect and the canonical symbol that it stands for. `adds` goes to the end of its
text, and its text holds no character of `refuses`. -/
structure Defect where
  defect : String
  symbol : String
  adds : String
  refuses : String
  deriving Inhabited

/-- How a language holds its statements. `lines` is true where a line is a statement. -/
structure Layout where
  opening : String
  head : String
  before : String
  margin : String
  closing : String
  lines : Bool

structure Language where
  name : String
  rows : List Row
  dirty : List Defect
  layout : Layout

/-- The layout of each language that this module reads and writes. -/
def layoutOf : String → Option Layout
  | "c" => some ⟨"#include <stdio.h>\n\n", "int main(void)", "\n{\n", "    ", "    return 0;\n}\n", false⟩
  | "python" => some ⟨"", "", "", "", "", true⟩
  | _ => none

/-- The rows of a tsv, each a function from a column's name to its cell. -/
def tableOf (text : String) : List (String → String) :=
  match ((text.replace "\r" "").splitOn "\n").filter (· != "") with
  | [] => []
  | head :: rest =>
    let columns := head.splitOn "\t"
    rest.map fun line =>
      let cells := columns.zip (line.splitOn "\t")
      fun column => (cells.lookup column).getD ""

/-- A cell read as the text between two quotes. -/
def cellText (cell : String) : String :=
  match readText (cell.toList ++ ['"']) with
  | some (text, _) => String.ofList text
  | none => cell

def rowsOf (text : String) : List Row :=
  (tableOf text).map fun cell =>
    ⟨⟨cell "transpiler", cell "word", cell "witness"⟩, cell "type", cell "probe", cell "expected"⟩

def dirtyOf (text : String) : List Defect :=
  (tableOf text).map fun cell => ⟨cell "defect", cell "symbol", cellText (cell "adds"), cell "refuses"⟩

def crossingsOf (text : String) : List LngLift.Crossing :=
  (tableOf text).map fun cell => ⟨cell "word", cell "type", cell "anchor", cell "target"⟩

/-- 1 where the probe of the row writes its expected output as a text. Such a probe is the canonical form. -/
def writes (row : Row) : Bool := row.type == "type" && (bare (tokensOf row.probe)).contains (.text row.expected)

/-- The faults of a dirty table against its canonical table: the three laws of a defect legend. -/
def faults (language : Language) : List String :=
  let symbols := language.rows.map (·.side.word)
  let canonical := (language.rows.filter writes).map (fun r => bare (tokensOf r.probe))
  let defects := language.dirty.map (fun d => bare (tokensOf d.defect))
  (language.dirty.filterMap fun d =>
    if canonical.contains (bare (tokensOf d.defect)) || bare (tokensOf d.defect) == bare (tokensOf language.layout.head) then
      some s!"{language.name}'s defect {d.defect} is canonical"
    else if !symbols.contains d.symbol then some s!"{language.name}'s defect {d.defect} stands for {d.symbol}, which is no symbol"
    else if defects.count (bare (tokensOf d.defect)) != 1 then some s!"{language.name}'s defect {d.defect} has two rows"
    else none)

/-! ## The read -/

/-- A symbol of a program: the row's word, and the text that it writes. -/
structure Symbol where
  word : String
  text : String
  deriving Inhabited

/-- A hole: a line and what it holds. -/
structure Hole where
  place : Nat
  symbol : String

def show_ : Token → String
  | .name word => word
  | .text value => "\"" ++ String.ofList (writeText value.toList) ++ "\""
  | .mark c => String.singleton c
  | .line words => words

def holeAt (placed : List Placed) (place : Nat) : Hole :=
  ⟨(placed.head?.map (·.place)).getD place, " ".intercalate ((bare placed).map show_)⟩

/-- The text that `statement` holds where `form` holds the text `gap`, or none where the two differ in another place. -/
def bind (gap : String) : List Token → List Token → Option String
  | [], [] => some ""
  | f :: form, g :: statement =>
    match f, g with
    | .text a, .text value =>
      if a == gap then (if form == statement then some value else none)
      else if a == value then bind gap form statement else none
    | a, b => if a == b then bind gap form statement else none
  | _, _ => none

/-- 1 where the text holds two question marks in a row, which C can read as the start of a trigraph. -/
def questions : List Char → Bool
  | '?' :: '?' :: _ => true
  | _ :: rest => questions rest
  | [] => false

/-- The gap of each form of a dirty table. -/
def gap : String := "text"

/-- The symbol of one statement: canonical, a defect, or none. -/
def symbolOf (language : Language) (statement : List Token) : Option Symbol :=
  let canonical := (language.rows.filter writes).findSome? fun row =>
    (bind row.expected (bare (tokensOf row.probe)) statement).map (⟨row.side.word, ·⟩)
  let found := canonical.orElse fun _ => language.dirty.findSome? fun d =>
    let form := bare (tokensOf d.defect)
    if !form.contains (.text gap) then none
    else (bind gap form statement).bind fun text =>
      if text.any (fun c => d.refuses.contains c) then none else some ⟨d.symbol, text ++ d.adds⟩
  found.filter fun symbol => !questions symbol.text.toList

/-- `placed` without the tokens `wanted` at its start, or none where it does not start with them. -/
def after (wanted : List Token) (placed : List Placed) : Option (List Placed) :=
  if bare (placed.take wanted.length) == wanted then some (placed.drop wanted.length) else none

/-- The statements of a body, each up to its semicolon. -/
def bySemicolon : List Placed → List Placed → List (List Placed)
  | [], [] => []
  | [], open_ => [open_.reverse]
  | p :: rest, open_ =>
    if p.token == .mark ';' then (p :: open_).reverse :: bySemicolon rest [] else bySemicolon rest (p :: open_)

/-- The word of the row that bridges to `program`. -/
def programOf (language : Language) : String :=
  ((language.rows.find? (·.side.transpiler == "program")).map (·.side.word)).getD ""

/-- The statements of the source, or the hole that its frame has. -/
def statements (language : Language) (source : String) : Except (List Hole) (List (List Placed)) :=
  let layout := language.layout
  if layout.lines then
    let numbered := ((source.replace "\r" "").splitOn "\n").zipIdx 1
    -- a line with a margin is no statement of its own
    .ok (numbered.filterMap fun (line, place) =>
      let placed := (tokensOf line).map fun p => { p with place := place }
      if placed.isEmpty then none
      else if line.startsWith " " || line.startsWith "\t" then some (⟨.mark ' ', place⟩ :: placed) else some placed)
  else
    let placed := tokensOf source
    let heads := bare (tokensOf layout.head) ::
      (language.dirty.filter (fun d => d.symbol == programOf language)).map (fun d => bare (tokensOf d.defect))
    match after (bare (tokensOf layout.opening)) placed with
    | none => .error [holeAt (placed.take 1) 1]
    | some rest =>
      match heads.findSome? (fun head => (after head rest).bind (after (bare (tokensOf layout.before)))) with
      | none => .error [holeAt (rest.takeWhile (·.token != .mark '{')) 1]
      | some body =>
        let closing := bare (tokensOf layout.closing)
        let count := body.length - closing.length
        if bare (body.drop count) == closing then .ok (bySemicolon (body.take count) [])
        else .error [holeAt (body.drop count) 1]

/-- The symbols of the source: its program, and then each output. Each hole where it has one. -/
def read (language : Language) (source : String) : Except (List Hole) (List Symbol) :=
  match statements language source with
  | .error holes => .error holes
  | .ok parts =>
    let read := parts.map fun part => (part, symbolOf language (bare part))
    match read.filterMap fun (part, symbol) => if symbol.isNone then some (holeAt part 1) else none with
    | [] => .ok (⟨programOf language, ""⟩ :: read.filterMap (·.2))
    | holes => .error holes

/-! ## The lift and the write -/

/-- The symbol's row in `target`, through `LngLift.lift`, or each refusal. -/
def liftSymbol (crossings : List LngLift.Crossing) (source target : Language) (symbol : Symbol) :
    Except (List String) (Row × String) :=
  match source.rows.find? (·.side.word == symbol.word) with
  | none => .error [s!"{source.name} has no symbol {symbol.word}"]
  | some row =>
    match LngLift.lift crossings (source.rows.map (·.side)) (target.rows.map (·.side)) source.name target.name
        row.side.transpiler with
    | .error refusals => .error refusals
    | .ok j => .ok (target.rows.getD j default, symbol.text)

/-- The canonical form of the row, with `text` in place of its expected output. -/
def written (row : Row) (text : String) : String :=
  row.probe.replace ("\"" ++ row.expected ++ "\"") ("\"" ++ String.ofList (writeText text.toList) ++ "\"")

/-- The source in the language of `target`, or each hole and each refusal. -/
def translate (crossings : List LngLift.Crossing) (source target : Language) (text : String) :
    Except (List String) String :=
  match faults source ++ faults target with
  | [] =>
    match read source text with
    | .error holes => .error (holes.map fun h => s!"line {h.place}: {source.name} has no symbol for {h.symbol}")
    | .ok symbols =>
      let lifted := symbols.map (liftSymbol crossings source target)
      match lifted.flatMap (fun l => match l with | .error refusals => refusals | .ok _ => []) with
      | [] =>
        let outputs := lifted.filterMap (fun l => match l with | .ok (row, value) => (if writes row then some (written row value) else none) | .error _ => none)
        let layout := target.layout
        .ok (layout.opening ++ layout.head ++ layout.before ++
          String.join (outputs.map fun o => layout.margin ++ o ++ "\n") ++ layout.closing)
      | refusals => .error refusals
  | wrong => .error wrong

end LngText
