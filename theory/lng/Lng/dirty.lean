import Lng.charts
import Lng.dirty_rows

/-!
# The dirty tables of the tree

A dirty table, `src/lng/<target>_dirty.tsv`, is the defect legend of its language over the canonical table. Each row
gives a defect and the canonical symbol that it stands for. `Lng/legend.lean` states the three laws of a legend. Each
theorem here proves one of them on the rows that harness.py lng prove writes.

* `disjoint`: no defect is a symbol or a probe of the canonical table.
* `target_closure`: each defect stands for a symbol of the canonical table.
* `one_to_one`: no defect of a language has two rows.
* `lifts`: the symbol of each defect has a witness, and every other language has a witnessed row for its bridge word.
-/

namespace Lng.Dirty

open Lng.Charts Lng.DirtyRows

/-- The rows of the canonical table of `target`. -/
def canonical (target : String) : List ChartRow := charts.filter (fun r => r.target == target)

/-- The languages of the dirty tables. -/
def languages : List String := ["c", "python"]

set_option maxRecDepth 20000 in
theorem disjoint : rows.all (fun d => (canonical d.target).all (fun r => r.symbol != d.defect) &&
    !probes.contains (d.target, d.defect)) = true := by decide

set_option maxRecDepth 20000 in
theorem target_closure : rows.all (fun d => (canonical d.target).any (fun r => r.symbol == d.symbol)) = true := by
  decide

set_option maxRecDepth 20000 in
theorem one_to_one : (rows.map (fun d => (d.target, d.defect))).Nodup := by decide

set_option maxRecDepth 20000 in
theorem lifts : rows.all (fun d => (canonical d.target).all (fun r => r.symbol != d.symbol ||
    (r.witness != "" && languages.all (fun m =>
      (canonical m).any (fun s => s.bridge == r.bridge && s.witness != ""))))) = true := by decide

end Lng.Dirty
