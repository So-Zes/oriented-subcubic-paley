module

public import Draft.Core.GateCellWeights
public import Draft.Core.GateSuffixColumns

@[expose] public section

/-! # Checking a fixed boundary prefix with shared intersections of suffix columns -/

namespace Seven.GateBits

open GateTable

def FitsColumn (v : Array Nat) (rad : List Nat) (pos : Nat) (kind : Kind) (first : Bool) : Prop :=
  ∀ x y : Fin 7, v[cellKey kind x.val y.val]! = Slice.dig rad pos (cellMask kind first x.val y.val)

instance (v : Array Nat) (rad : List Nat) (pos : Nat) (kind : Kind) (first : Bool) :
    Decidable (FitsColumn v rad pos kind first) :=
  inferInstanceAs (Decidable (∀ x y : Fin 7,
    v[cellKey kind x.val y.val]! = Slice.dig rad pos (cellMask kind first x.val y.val)))

inductive ColumnFacts (rad : List Nat) : Nat → Nat → List Cell → List (Array Nat) → Prop where
  | nil (j pos : Nat) : ColumnFacts rad j pos [] []
  | cons {j pos : Nat} {c : Cell} {cs : List Cell} {v : Array Nat} {vs : List (Array Nat)}
      (table : FitsColumn v rad pos c.kind (decide (j=0)))
      (rest : ColumnFacts rad (j+1) (pos+1) cs vs) : ColumnFacts rad j pos (c::cs) (v::vs)

def columnProduct (top word : Nat) : List Cell → List (Array Nat) → Nat
  | [], [] => top
  | c::cs, t::ts => t[cellKey c.kind (value word c.left) (value word c.right)]! &&& columnProduct top word cs ts
  | _, _ => 0

theorem ColumnFacts.product_eq {rad : List Nat} {pos j : Nat} {cs : List Cell} {vs : List (Array Nat)}
    (views : ColumnFacts rad j pos cs vs) (w : Nat) :
    columnProduct (Slice.ones rad) w cs vs=suffixColumns rad w j pos cs := by
  induction views with
  | nil => rfl
  | @cons j pos c cs v vs table _ ih =>
    have small (i : Nat) : value w i < 7 := Nat.mod_lt _ (by decide)
    have atKey := table ⟨value w c.left,small _⟩ ⟨value w c.right,small _⟩
    rw [columnProduct,suffixColumns,ih,atKey,Cell.mask_value]

def prefixAllowed (w j : Nat) : Nat → Nat → List Cell → Bool
  | 0, _, _ => true
  | _+1, _, [] => false
  | k+1, n, c::cs =>
    let step := Slice.size ((bases none (j+1) cs).take k)
    (c.allowed none j w).testBit (n/step) && prefixAllowed w (j+1) k (n%step) cs

theorem fibre_prefix (w j k n : Nat) (cs : List Cell) (room : k ≤ cs.length) :
    fibre none w j k n cs =
      if prefixAllowed w j k n cs then rectangle none w (j+k) (cs.drop k) else 0 := by
  induction k generalizing j n cs with
  | zero => rfl
  | succ k ih =>
    cases cs with
    | nil => simp at room
    | cons c cs =>
      rw [fibre,prefixAllowed]
      split
      · rename_i on
        rw [ih (j+1) _ cs (by simpa using room)]
        simp only [on,Bool.true_and,List.drop_succ_cons,Nat.succ_add,Nat.add_succ]
      · rename_i off
        have down := Bool.eq_false_iff.2 off
        simp [down]

def columnCover (edges : List (Nat×Nat)) (cs : List Cell) (v : List (Array Nat)) (k n : Nat) : List Nat → Nat
  | [] => 0
  | w::ws =>
    let tail := cs.drop k
    let radix := bases none k tail
    (if direct edges w && prefixAllowed w 0 k n cs then columnProduct (Slice.ones radix) w tail v else 0) |||
      columnCover edges cs v k n ws

theorem columnCover_eq {v : List (Array Nat)} (edges : List (Nat×Nat)) (cs : List Cell) (k n : Nat) (ws : List Nat)
    (bound : k ≤ cs.length) (views : ColumnFacts (bases none k (cs.drop k)) k 0 (cs.drop k) v) :
    columnCover edges cs v k n ws=fibreCover none edges cs k n ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [columnCover,fibreCover,ih,views.product_eq,suffixColumns_eq,fibre_prefix _ _ _ _ _ bound,Nat.zero_add]
    cases direct edges w <;> cases prefixAllowed w 0 k n cs <;> rfl

def ModeRow.columnCheck (row : ModeRow) (v : List (Array Nat)) (m : PrintModel) (c : Chunk) : Bool :=
  let a := m.layout row.code
  let suffix := (bases none 0 a.cells).drop row.cut
  let whereBad := badInside row.bad c.number (Slice.size suffix)
  (columnCover a.direct a.cells v row.cut c.number c.words ||| errors whereBad)==Slice.ones suffix

theorem ModeRow.check_from_columns {row : ModeRow} {v : List (Array Nat)} {m : PrintModel} {c : Chunk}
    (bound : row.cut ≤ (m.layout row.code).cells.length)
    (views : ColumnFacts (bases none row.cut ((m.layout row.code).cells.drop row.cut)) row.cut 0
      ((m.layout row.code).cells.drop row.cut) v)
    (ok : row.columnCheck v m c=true) : row.check m c=true := by
  simpa only [ModeRow.columnCheck,columnCover_eq _ _ _ _ _ bound views,ModeRow.check,goodChunk] using ok

end Seven.GateBits
