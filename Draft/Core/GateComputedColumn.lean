module

public import Draft.Core.GateColumnBlocks
public import Draft.Parts.Kernel.RowCache

@[expose] public section

/-! # Constructing a port's shared column chart from its 49 endpoint colours -/

namespace Seven.GateBits

open GateTable

def columnValues (rad : List Nat) (pos : Nat) (k : Kind) (first : Bool) : List Nat :=
  (List.range (if k=.tip then 7 else 49)).map fun t =>
    Slice.fdig rad pos (cellMask k first (if k=.tip then t else t/7) (t%7))

abbrev computedColumn (rad : List Nat) (pos : Nat) (k : Kind) (first : Bool) :=
  (columnValues rad pos k first).toArray

theorem computedColumn_correct (rad : List Nat) (pos : Nat) (k : Kind) (first : Bool) :
    FitsColumn (computedColumn rad pos k first) rad pos k first := by
  intro x y
  have hx := x.isLt
  have hy := y.isLt
  have bound : cellKey k x.val y.val < (if k=.tip then 7 else 49) := by
    cases k <;> simp [cellKey] <;> omega
  have sx : (7*x.val+y.val)/7=x.val := by omega
  have sy : (7*x.val+y.val)%7=y.val := by omega
  rw [getElem!_pos _ _ (by simpa [computedColumn,columnValues] using bound),List.getElem_toArray]
  unfold columnValues
  rw [List.getElem_map,List.getElem_range]
  cases k <;> simp [cellKey,sx,sy,cellMask,Slice.fdig_eq]

/-- Each suffix slot shares its full column for every central word in the block. -/
def suffixChart (rad : List Nat) : Nat → Nat → List Cell → List (Array Nat)
  | _, _, [] => []
  | j, pos, c::cs =>
      computedColumn rad pos c.kind (decide (j=0)) :: suffixChart rad (j+1) (pos+1) cs

theorem suffixChart_correct (rad : List Nat) (j pos : Nat) (cs : List Cell) :
    ColumnFacts rad j pos cs (suffixChart rad j pos cs) := by
  induction cs generalizing j pos with
  | nil => exact .nil j pos
  | cons c cs ih =>
    exact .cons (computedColumn_correct rad pos c.kind (decide (j=0))) (ih (j+1) (pos+1))

def ModeRow.cachedCheck (row : ModeRow) (model : PrintModel) (chunk : Chunk) : Bool :=
  let tail := (model.layout row.code).cells.drop row.cut
  let rad := bases none row.cut tail
  row.columnCheck (suffixChart rad row.cut 0 tail) model chunk

theorem ModeRow.check_cached {row : ModeRow} {model : PrintModel} {chunk : Chunk}
    (room : row.cut ≤ (model.layout row.code).cells.length) (ok : row.cachedCheck model chunk=true) :
    row.check model chunk=true :=
  ModeRow.check_from_columns room (suffixChart_correct ..) ok

end Seven.GateBits
