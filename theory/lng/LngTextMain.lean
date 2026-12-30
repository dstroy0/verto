import LngText

/-!
# lng_text, the program that translates one source

    lng_text <folder of the tables> <from> <to> <source> <target> [<flavor>]

A flavor is the dirty table of an author or an institution, `flavors/<language>_<flavor>_dirty.tsv` in the folder. Its rows go
over those of the language. Each of the two languages can have one, and a key in both of them carries a form across.

It reads the source, and writes the target. It exits with 1 where the source has a hole or a lift refuses. It then
prints each one and writes nothing.
-/

open LngText

def languageOf (folder name : String) : IO Language := do
  let some layout := layoutOf name | throw (IO.userError s!"lng_text has no layout for {name}")
  let rows ← IO.FS.readFile s!"{folder}/{name}_lng.tsv"
  let signed ← IO.FS.readFile s!"{folder}/{name}_signed.tsv"
  let wide ← IO.FS.readFile s!"{folder}/{name}_wide.tsv"
  let long ← IO.FS.readFile s!"{folder}/{name}_signed_wide.tsv"
  let dirty ← IO.FS.readFile s!"{folder}/{name}_dirty.tsv"
  return ⟨name, rowsOf rows, rowsOf signed, rowsOf wide, rowsOf long, dirtyOf dirty, layout⟩

def main (words : List String) : IO UInt32 := do
  let folder :: fromName :: toName :: source :: target :: flavor := words
    | IO.eprintln "usage: lng_text <folder of the tables> <from> <to> <source> <target> [<flavor>]"; return 2
  -- a bridge word is a word of the transpiler, or a compound of them
  let crossings := crossingsOf (← IO.FS.readFile s!"{folder}/transpiler_lng.tsv") ++ crossingsOf (← IO.FS.readFile s!"{folder}/compound_lng.tsv")
  let mut origin ← languageOf folder fromName
  let mut other ← languageOf folder toName
  for name in flavor do
    let own : System.FilePath := s!"{folder}/flavors/{fromName}_{name}_dirty.tsv"
    let there : System.FilePath := s!"{folder}/flavors/{toName}_{name}_dirty.tsv"
    if !(← own.pathExists) && !(← there.pathExists) then
      IO.eprintln s!"lng_text has no flavor {name}"
      return 2
    if ← own.pathExists then origin := flavored origin (dirtyOf (← IO.FS.readFile own))
    if ← there.pathExists then other := flavored other (dirtyOf (← IO.FS.readFile there))
  match translate crossings origin other (← IO.FS.readFile source) with
  | .ok text =>
    IO.FS.writeFile target text
    return 0
  | .error refusals =>
    for refusal in refusals do IO.eprintln s!"{source}: {refusal}"
    return 1
