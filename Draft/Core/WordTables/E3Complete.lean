module

public import Draft.Core.WordTables.E3Rows0
public import Draft.Core.WordTables.E3Rows1
public import Draft.Core.WordTables.E3Rows2
public import Draft.Core.WordTables.E3Rows3
public import Draft.Core.WordTables.E3Rows4
public import Draft.Core.WordTables.E3Rows5
public import Draft.Core.WordTables.E3Rows6
public import Draft.Core.WordTables.E3Rows7
public import Draft.Core.WordTables.E3Rows8
public import Draft.Core.WordTables.E3Rows9
public import Draft.Core.WordTables.E3Rows10
public import Draft.Core.WordTables.E3Rows11
public import Draft.Core.WordTables.E3Rows12
public import Draft.Core.WordTables.E3Rows13
public import Draft.Core.WordTables.E3Rows14
public import Draft.Core.WordTables.E3Rows15

@[expose] public section

/-! Every state in the E family at port 3 is certified. -/

namespace Seven.TwoOpen.E3

theorem all_rows (i : Index 4) : ∃ u v, RowCheck 4 profiles i u v := by
  have bound : i.val < 3481 := i.isLt
  let pos : Fin 224 := ⟨i.val%224,Nat.mod_lt _ (by decide)⟩
  let b : Fin 16 := ⟨i.val/224,by omega⟩
  have eq : index 4 (224*b.val+pos.val) = i := by
    apply Fin.ext
    change (224*(i.val/224)+i.val%224)%3481 = i.val
    omega
  suffices batches : ∀ k : Fin 16, ∃ u v, RowCheck 4 profiles (index 4 (224*k.val+pos.val)) u v by
    simpa only [eq] using batches b
  intro k
  fin_cases k
  exacts [block0 pos,block1 pos,block2 pos,block3 pos,block4 pos,block5 pos,block6 pos,block7 pos,block8 pos,block9 pos,block10 pos,block11 pos,block12 pos,block13 pos,block14 pos,block15 pos]

end Seven.TwoOpen.E3
