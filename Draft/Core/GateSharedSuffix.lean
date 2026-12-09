module

public import Draft.Core.GateComputedColumn

@[expose] public section

/-!
# Port columns shared by different numbered exterior graphs

The radix, the position and the port kind determine a whole column. Vertex
names enter only when a central colouring selects a pair of colours from
that column. The same list of columns therefore serves every numbered
stencil with the given suffix of port kinds.
-/

namespace Seven.GateBits
open GateTable

/-- A list of intervals of allowed digits. Each digit occupies `width` consecutive bits. -/
def intervalBits (width : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (lo, len) :: rest =>
      (((1 <<< (len*width)) - 1) <<< (lo*width)) ||| intervalBits width rest

theorem fits_stored_column {table : Array Nat} {rad : List Nat} {slot : Nat}
    {kind : Kind} {first : Bool} (checked : table = computedColumn rad slot kind first) :
    FitsColumn table rad slot kind first := by
  rw [checked]
  exact computedColumn_correct rad slot kind first

/-- The numerical tables know which type of port is at each slot. -/
inductive KindColumns (rad : List Nat) : Nat → Nat → List Kind → List (Array Nat) → Prop where
  | nil (j pos : Nat) : KindColumns rad j pos [] []
  | cons {j pos kind kinds table tables}
      (slot : FitsColumn table rad pos kind (decide (j = 0)))
      (tail : KindColumns rad (j+1) (pos+1) kinds tables) :
      KindColumns rad j pos (kind :: kinds) (table :: tables)

theorem KindColumns.read {rad j pos kinds tables}
    (columns : KindColumns rad j pos kinds tables) :
    ∀ cs : List Cell, cs.map Cell.kind = kinds → ColumnFacts rad j pos cs tables := by
  induction columns with
  | nil j pos =>
    intro cs same
    cases cs with
    | nil => exact .nil j pos
    | cons c cs => cases same
  | cons slot _ ih =>
    intro cs same
    cases cs with
    | nil => cases same
    | cons c cs =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      exact .cons (head.symm ▸ slot) (ih cs tail)

theorem ModeRow.check_shared {row : ModeRow} {model : PrintModel} {chunk : Chunk}
    {rad : List Nat} {kinds : List Kind} {tables : List (Array Nat)}
    (room : row.cut ≤ (model.layout row.code).cells.length)
    (ports : ((model.layout row.code).cells.drop row.cut).map Cell.kind = kinds)
    (radix : bases none row.cut ((model.layout row.code).cells.drop row.cut) = rad)
    (columns : KindColumns rad row.cut 0 kinds tables)
    (covered : row.columnCheck tables model chunk = true) : row.check model chunk = true := by
  apply ModeRow.check_from_columns room ?_ covered
  rw [radix]
  exact columns.read _ ports

end Seven.GateBits
