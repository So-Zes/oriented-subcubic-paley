module

public import Draft.Core.WordTables.E1Rows0
public import Draft.Core.WordTables.E1Rows1
public import Draft.Core.WordTables.E1Rows2
public import Draft.Core.WordTables.E1Rows3
public import Draft.Core.WordTables.E1Rows4
public import Draft.Core.WordTables.E1Rows5
public import Draft.Core.WordTables.E1Rows6
public import Draft.Core.WordTables.E1Rows7
public import Draft.Core.WordTables.E1Rows8
public import Draft.Core.WordTables.E1Rows9
public import Draft.Core.WordTables.E1Rows10
public import Draft.Core.WordTables.E1Rows11
public import Draft.Core.WordTables.E1Rows12
public import Draft.Core.WordTables.E1Rows13
public import Draft.Core.WordTables.E1Rows14
public import Draft.Core.WordTables.E1Rows15

@[expose] public section

/-! Every state in the E family at port 1 is certified. -/

namespace Seven.TwoOpen.E1

theorem all_rows (i : Index 3) : ∃ u v, RowCheck 3 profiles i u v := by
  have bound : i.val < 3479 := i.isLt
  let pos : Fin 224 := ⟨i.val%224,Nat.mod_lt _ (by decide)⟩
  let b : Fin 16 := ⟨i.val/224,by omega⟩
  have eq : index 3 (224*b.val+pos.val) = i := by
    apply Fin.ext
    change (224*(i.val/224)+i.val%224)%3479 = i.val
    omega
  suffices batches : ∀ k : Fin 16, ∃ u v, RowCheck 3 profiles (index 3 (224*k.val+pos.val)) u v by
    simpa only [eq] using batches b
  intro k
  fin_cases k
  exacts [block0 pos,block1 pos,block2 pos,block3 pos,block4 pos,block5 pos,block6 pos,block7 pos,block8 pos,block9 pos,block10 pos,block11 pos,block12 pos,block13 pos,block14 pos,block15 pos]

end Seven.TwoOpen.E1
