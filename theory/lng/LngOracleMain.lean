import LngText

/-!
# lng_oracle, what the C program of the transpiler must print

    lng_oracle tokens <folder of the tables> <language> <source>...

It prints each comment and each token of a source, in the words of `lng_move tokens` (src/lng/lng_move.c). The rules are
those that the translation runs: `spliced`, `parted` and `tokensOf` of LngText.lean. `harness.py same` holds the C program
to this text.
-/

open LngText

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

/-- The comments and the tokens of a source. C joins a line that ends in a backslash to the next one. -/
def tokenLines (remarks : Remarks) (block : Bool) (text : String) : List String :=
  let text := (text.replace "\r" "").toList
  let (code, notes) := parted remarks 1 true 0 false (if block then text else spliced 0 text)
  notes.map commentLine ++ (tokensOf block (String.ofList code)).map tokenLine

def main (words : List String) : IO UInt32 := do
  let "tokens" :: folder :: name :: sources := words
    | IO.eprintln "usage: lng_oracle tokens <folder of the tables> <language> <source>..."; return 2
  let some layout := layoutOf name | IO.eprintln s!"no table has the texts of {name}"; return 2
  let language : Language := ⟨name, rowsOf (← IO.FS.readFile s!"{folder}/{name}_lng.tsv"), [], [], [], [], layout⟩
  let out ← IO.getStdout
  for source in sources do
    for line in tokenLines (remarksOf language) layout.block (← IO.FS.readFile source) do out.putStr (line ++ "\n")
    out.putStr "end\n"
  return 0
