import LngText

/-!
# lng_oracle, what the C program of the transpiler must print

    lng_oracle tokens <folder of the tables> <language> <source>...
    lng_oracle expressions <folder of the tables> <language> <source>...

It prints what `lng_move` (src/lng/lng_move.c) prints for the same words. The rules are those that the translation runs:
`spliced`, `parted`, `tokensOf` and `expression` of LngText.lean. `harness.py same` compares the two texts.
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

def main (words : List String) : IO UInt32 := do
  let command :: folder :: name :: sources := words
    | IO.eprintln "usage: lng_oracle tokens | expressions <folder of the tables> <language> <source>..."; return 2
  let some layout := layoutOf name | IO.eprintln s!"no table has the texts of {name}"; return 2
  let language : Language := ⟨name, rowsOf (← IO.FS.readFile s!"{folder}/{name}_lng.tsv"), [], [], [], dirtyOf (← IO.FS.readFile s!"{folder}/{name}_dirty.tsv"), layout⟩
  let syntax_ := syntaxOf language
  let lines := if command == "expressions" then expressionLines syntax_ (remarksOf language) else tokenLines (remarksOf language) layout.block
  let out ← IO.getStdout
  for source in sources do
    for line in lines (← IO.FS.readFile source) do out.putStr (line ++ "\n")
    out.putStr "end\n"
  return 0
