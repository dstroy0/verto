import LngText

/-!
# lng_oracle, what the C program of the transpiler must print

    lng_oracle tokens <tables> <language> <source>...
    lng_oracle expressions <tables> <language> <source>...
    lng_oracle values <tables> <language> <names> <source>...
    lng_oracle programs <tables> <language> <source>...

`<tables>` is the folder of the tables.
It prints what `lng_move` (src/lng/lng_move.c) prints for the same words. The rules are those that the translation runs:
`spliced`, `parted`, `tokensOf`, `expression`, `exprC` and `read` of LngText.lean. `harness.py same` compares the two texts.
-/

open LngText LngProgram

/-- A text on one line, with a backslash before each backslash. -/
def shown (text : String) : String :=
  String.join (text.toList.map fun c => if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\t' then "\\t" else String.singleton c)

def flag (b : Bool) : String := if b then "1" else "0"

def commentLine (n : Note) : String :=
  "\t".intercalate ["comment", toString n.line, toString n.last, toString n.margin, flag n.own, flag n.remark.block, flag n.closing, shown n.remark.text]

def tokenLine (p : Placed) : String :=
  let (kind, said) := match p.token with
    | .name word => ("name", word)
    | .num word => ("number", word)
    | .text value => ("text", value)
    | .mark word => ("mark", word)
    | .line words => ("line", words)
    | .note _ remark => ("note", remark.text)
  "\t".intercalate [kind, toString p.place, shown said]

/-- The code of a source and its comments. C joins a line that ends in a backslash to the next one. -/
def codeOf (remarks : Remarks) (block : Bool) (text : String) : String × List Note :=
  let text := (text.replace "\r" "").toList
  let (code, notes) := parted remarks 1 true 0 false (if block then text else spliced 0 text)
  (String.ofList code, notes)

def tokenLines (remarks : Remarks) (block : Bool) (text : String) : List String :=
  let (code, notes) := codeOf remarks block text
  notes.map commentLine ++ (tokensOf block code).map tokenLine

/-- A form of the table of texts as a record. It has its part, its type, the count of its values, and its first token. -/
def formSaid (part : String) (type : Ty) (parts : Nat) (token : String) : String := s!"f:{part}:{tyPart type}:{parts}:{token}"

/-- The first token of a part of Python. -/
def firstOf (part : String) : String := match tokensOf true (partOf true part) with
  | ⟨token, _⟩ :: _ => token.shown
  | [] => ""

/-- The records of an expression, each one after the records of its parts. -/
partial def recordsOf (block : Bool) (out : Array String) : LngText.Raw → Array String
  | .name word => out.push s!"n:{word}"
  | .num value unsigned text => out.push s!"d:{value}:{flag unsigned}:{text}"
  | .pick false test yes no => (recordsOf block (recordsOf block (recordsOf block out test) yes) no).push "p"
  | .pick true test yes no => (recordsOf block (recordsOf block (recordsOf block out yes) test) no).push "p"
  | .bin mark left right =>
    if !block && mark == beforeMark then (recordsOf block out left).push (if right == .name "+" then "s:0" else "s:1")
    else
      let parts := recordsOf block (recordsOf block out left) right
      parts.push (if mark == ":=" then formSaid "set_value" .int 2 (firstOf "set_value")
        else if mark == beforeMark then formSaid "before" .int 2 (firstOf "before")
        else if mark.endsWith " as a value" then "=:" ++ (mark.splitOn " ").headD ""
        else match [Ty.int, .long].find? (remainderMark · == mark) with
          | some t => formSaid "remainder" t 2 (firstOf "remainder")
          | none => if mark.startsWith "." then s!"l:{String.ofList (mark.toList.drop 1)}:2" else "b:" ++ mark)
  | .un mark left =>
    let part := recordsOf block out left
    if !block then part.push (match Ty.all.find? (castMark · == mark) with | some t => "t:" ++ tyPart t | none => "u:" ++ mark)
    else if mark.startsWith countStart then
      let number := String.ofList ((mark.toList.drop countStart.length).takeWhile (· != ')'))
      part.push (formSaid "count" .int 1 number)
    else part.push (match mark with
      | "length" => formSaid "length" .word 1 (match left with | .name word => word | _ => "")
      | "abs" => "z"
      | "int" => "a"
      | "ctypes.c_int32" => formSaid "to_signed_word" .int 1 (firstOf "to_signed_word")
      | "ctypes.c_int64" => formSaid "to_signed_wide" .int 1 (firstOf "to_signed_wide")
      | "yield" => formSaid "wait" .int 1 (firstOf "wait")
      | _ => match [Ty.int, .long].find? (fitMark · == mark), Ty.all.find? (className · == mark) with
        | some t, _ => formSaid "fit" t 1 (firstOf "fit")
        | none, some t => "k:" ++ tyPart t
        | none, none => if mark.startsWith "." then s!"l:{String.ofList (mark.toList.drop 1)}:1" else "u:" ++ mark)
  | .call name args =>
    let parts := (argumentsIn args)
    let all := recordsOf block out args
    all.push (if block && name == partOf true "ratio" then formSaid "ratio" .int parts (firstOf "ratio") else s!"c:{name}:{parts}")
  | .at_ name args => (recordsOf block out args).push s!"i:{name}:{argumentsIn args}"
  | .arg first rest => recordsOf block (recordsOf block out first) rest
  | .none => out
where
  argumentsIn : LngText.Raw → Nat
    | .arg _ rest => argumentsIn rest + 1
    | _ => 0

/-- The expression that starts at each token, with the token after it. -/
def expressionLines (syntax_ : Syntax_) (remarks : Remarks) (text : String) : List String :=
  let placed := tokensOf syntax_.block (codeOf remarks syntax_.block text).1
  let count := placed.length
  let rec each : Nat → List Placed → List String
    | _, [] => []
    | at_, p :: rest =>
      match expression syntax_ (p :: rest) with
      | some (raw, after) =>
        ("\t".intercalate ["expression", toString at_, toString (count - after.length), String.join ((recordsOf syntax_.block #[] raw).toList.map (" " ++ ·))]) :: each (at_ + 1) rest
      | none => each (at_ + 1) rest
  each 0 placed

/-- The names of a table: a row for each variable, array, function and parameter. The rows of the parameters of a function
stand right after its own. An array that is an argument has 0 as its first size. -/
def namesOf (text : String) : Names :=
  let type := fun (cell : String → String) => Ty.all.find? (·.word_ == cell "type")
  let sizes := fun (cell : String → String) => ((cell "sizes").splitOn " ").filterMap String.toNat?
  let names := (tableOf text).foldl (init := ({ types := [], functions := [], arrays := [], chains := [], consts := [], foreign := [] } : Names)) fun names cell =>
    let name := cell "name"
    if cell "kind" == "function" then
      { names with functions := { name := name, parameters := [], answer := type cell, body := .done } :: names.functions }
    else if cell "kind" == "parameter" then
      match names.functions with
      | f :: rest =>
        let made : Parameter := { name := "", type := (type cell).getD .word, array := !(sizes cell).isEmpty, rows := (sizes cell).drop 1 }
        { names with functions := { f with parameters := f.parameters ++ [made] } :: rest }
      | [] => names
    else
      let names := if cell "rule" == "constant" then { names with consts := name :: names.consts }
        else if cell "rule" == "foreign" then { names with foreign := name :: names.foreign } else names
      match sizes cell, type cell with
      | [], some t => { names with types := (name, t) :: names.types }
      | [], none => names
      | first :: rest, t =>
        { names with arrays := { name := name, type := t.getD .word, sizes := (if first == 0 then none else some first) :: rest.map some, parameter := first == 0 } :: names.arrays }
  names

/-- The records of a value, each one after the records of its parts. -/
def valuesOf (out : Array String) : Expr → Array String
  | .var t x => out.push s!"v:{t.word_}:{x}"
  | .num t n => out.push s!"d:{t.word_}:{n}"
  | .bin op t l r => (valuesOf (valuesOf out l) r).push s!"b:{op.word}:{t.word_}"
  | .un op t l => (valuesOf out l).push s!"u:{op.word}:{t.word_}"
  | .cast t l => (valuesOf out l).push s!"t:{t.word_}"
  | .cmp op t l r => (valuesOf (valuesOf out l) r).push s!"c:{op.word}:{t.word_}"
  | .unless l => (valuesOf out l).push "!"
  | .both l r => (valuesOf (valuesOf out l) r).push "&"
  | .either l r => (valuesOf (valuesOf out l) r).push "|"
  | .pick t test yes no => (valuesOf (valuesOf (valuesOf out test) yes) no).push s!"p:{t.word_}"
  | .call t f args => (valuesOf out args).push s!"f:{t.word_}:{f}:{(argumentsOf args).length}"
  | .at_ t x indexes => (valuesOf out indexes).push s!"i:{t.word_}:{x}:{(argumentsOf indexes).length}"
  | .ref t x => out.push s!"r:{t.word_}:{x}"
  | .length x => out.push s!"l:{x}"
  | .assign t x e => (valuesOf out e).push s!"=:{t.word_}:{x}"
  | .post op t x => out.push s!"s:{op.word}:{t.word_}:{x}"
  | .arg first rest => valuesOf (valuesOf out first) rest
  | .none => out

/-- The value of the expression that starts at each token, or its question. It has two lines. A signed sum has no value past
its type in the first one, and it wraps in the second one. -/
def valueLines (forms : Forms) (names : Names) (text : String) : List String :=
  let rec each : Nat → List Placed → List String
    | _, [] => []
    | at_, p :: rest =>
      let made := match expression forms.syntax_ (p :: rest) with
        | some (raw, _) => [false, true].map fun wraps =>
          match exprC { forms with wraps } names raw with
          | .ok e => "\t".intercalate ["value", toString at_, flag wraps, String.join ((valuesOf #[] e).toList.map (" " ++ ·))]
          | .error question => "\t".intercalate ["question", toString at_, flag wraps, question]
        | none => []
      made ++ each (at_ + 1) rest
  each 0 (tokensOf forms.syntax_.block (codeOf forms.remarks forms.syntax_.block text).1)

/-- The records of a value on one line, each with a space before it. -/
def valueSaid (e : Expr) : String := String.join ((valuesOf #[] e).toList.map (" " ++ ·))

/-- A statement on each line, after its depth. The parts of a statement stand one deeper than the statement, and a part with a
name of its own stands under that name. -/
partial def statementLines (depth : Nat) (out : Array String) (p : Program) : Array String :=
  let line := fun (cells : List String) => "\t".intercalate (toString depth :: cells)
  let part := fun (name : String) (p : Program) (out : Array String) => statementLines (depth + 1) (out.push (line [name])) p
  match p with
  | .done => out
  | .set t x e rest => statementLines depth (out.push (line ["set", t.word_, x, valueSaid e])) rest
  | .update op x e rest => statementLines depth (out.push (line ["update", op.word, x, valueSaid e])) rest
  | .out e rest => statementLines depth (out.push (line ["out", valueSaid e])) rest
  | .text t rest => statementLines depth (out.push (line ["text", shown t])) rest
  | .act f args rest => statementLines depth (out.push (line ["act", f, valueSaid args])) rest
  | .branch t yes no rest => statementLines depth (part "no" no (part "yes" yes (out.push (line ["branch", valueSaid t])))) rest
  | .loop t body rest => statementLines depth (part "body" body (out.push (line ["loop", valueSaid t]))) rest
  | .for_ first t step body rest =>
    statementLines depth (part "body" body (part "step" step (part "first" first (out.push (line ["for", valueSaid t]))))) rest
  | .ret e rest => statementLines depth (out.push (line ["answer", valueSaid e])) rest
  | .leave rest => statementLines depth (out.push (line ["leave"])) rest
  | .stop rest => statementLines depth (out.push (line ["stop"])) rest
  | .next rest => statementLines depth (out.push (line ["next"])) rest
  | .declare t x rest => statementLines depth (out.push (line ["declare", t.word_, x])) rest
  | .bind t x e rest => statementLines depth (out.push (line ["bind", t.word_, x, valueSaid e])) rest
  | .marks ws rest => statementLines depth (out.push (line ("marks" :: ws))) rest
  | .note beside r rest => statementLines depth (out.push (line ["note", flag beside, flag r.block, shown r.text])) rest
  | .array t x sizes first rest => statementLines depth (out.push (line ["array", t.word_, x, valueSaid sizes, valueSaid first])) rest
  | .store t x i e rest => statementLines depth (out.push (line ["store", t.word_, x, valueSaid i, valueSaid e])) rest
  | .clear t x byte rest => statementLines depth (out.push (line ["clear", t.word_, x, toString byte])) rest
  | .quit e rest => statementLines depth (out.push (line ["quit", valueSaid e])) rest
  | .abort rest => statementLines depth (out.push (line ["abort"])) rest

/-- A parameter: its type, its name, its shape, its sizes after the first one, and the words of its declaration. -/
def parameterLine (p : Parameter) : String :=
  let shape := if !p.array then "value" else match p.shape with | .pointer => "pointer" | .bare => "bare" | .sized n => s!"sized {n}"
  "\t".intercalate (["parameter", p.type.word_, p.name, shape, " ".intercalate (p.rows.map toString)] ++ p.marks)

/-- The program of a whole source: the comments at its top, the variables outside the functions, each function and the main
program. A source with a question has the lines of its questions alone. -/
def programLines (language : Language) (text : String) : List String :=
  let remark := fun (r : Remark) => "\t".intercalate ["remark", flag r.block, shown r.text]
  match read language text with
  | .error questions => questions.map fun question => "question\t" ++ shown question
  | .ok source =>
    source.notes.map remark ++ "statics" :: (statementLines 1 #[] source.statics).toList ++
      source.functions.flatMap (fun f =>
        "\t".intercalate (["function", (f.answer.map (·.word_)).getD "none", f.name] ++ f.marks) :: f.notes.map remark ++ f.parameters.map parameterLine ++
          (statementLines 1 #[] f.body).toList) ++ "main" :: (statementLines 1 #[] source.main).toList

def main (words : List String) : IO UInt32 := do
  let command :: folder :: name :: sources := words
    | IO.eprintln "usage: lng_oracle tokens | expressions | values | programs <folder of the tables> <language> [<names>] <source>..."; return 2
  let some layout := layoutOf name | IO.eprintln s!"no table has the texts of {name}"; return 2
  let language : Language := ⟨name, rowsOf (← IO.FS.readFile s!"{folder}/{name}_lng.tsv"), [], [], [], dirtyOf (← IO.FS.readFile s!"{folder}/{name}_dirty.tsv"), layout⟩
  let syntax_ := syntaxOf language
  let values := command == "values"
  let names ← if values then namesOf <$> IO.FS.readFile (sources.headD "") else pure default
  let sources := if values then sources.drop 1 else sources
  let lines := if values then valueLines (formsOf language) names
    else if command == "programs" then programLines language
    else if command == "expressions" then expressionLines syntax_ (remarksOf language) else tokenLines (remarksOf language) layout.block
  let out ← IO.getStdout
  for source in sources do
    for line in lines (← IO.FS.readFile source) do out.putStr (line ++ "\n")
    out.putStr "end\n"
  return 0
