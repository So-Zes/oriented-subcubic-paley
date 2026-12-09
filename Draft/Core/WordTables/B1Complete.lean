module

public import Draft.Core.WordTables.B1Rows0
public import Draft.Core.WordTables.B1Rows1
public import Draft.Core.WordTables.B1Rows2
public import Draft.Core.WordTables.B1Rows3
public import Draft.Core.WordTables.B1Rows4
public import Draft.Core.WordTables.B1Rows5
public import Draft.Core.WordTables.B1Rows6
public import Draft.Core.WordTables.B1Rows7
public import Draft.Core.WordTables.B1Rows8
public import Draft.Core.WordTables.B1Rows9
public import Draft.Core.WordTables.B1Rows10
public import Draft.Core.WordTables.B1Rows11
public import Draft.Core.WordTables.B1Rows12
public import Draft.Core.WordTables.B1Rows13
public import Draft.Core.WordTables.B1Rows14
public import Draft.Core.WordTables.B1Rows15
public import Draft.Core.WordTables.B1Rows16
public import Draft.Core.WordTables.B1Rows17
public import Draft.Core.WordTables.B1Rows18
public import Draft.Core.WordTables.B1Rows19
public import Draft.Core.WordTables.B1Rows20
public import Draft.Core.WordTables.B1Data

@[expose] public section

/-! Every state in the B family at port 1 is certified. -/

namespace Seven.TwoOpen.B1

theorem all_rows (i : Index 1) : ∃ u v, RowCheck 1 profiles i u v := by
  have bound : i.val < 4628 := i.isLt
  let pos : Fin 224 := ⟨i.val%224,Nat.mod_lt _ (by decide)⟩
  let b : Fin 21 := ⟨i.val/224,by omega⟩
  have eq : index 1 (224*b.val+pos.val) = i := by
    apply Fin.ext
    change (224*(i.val/224)+i.val%224)%4628 = i.val
    omega
  suffices batches : ∀ k : Fin 21, ∃ u v, RowCheck 1 profiles (index 1 (224*k.val+pos.val)) u v by
    simpa only [eq] using batches b
  intro k
  fin_cases k
  exacts [block0 pos,block1 pos,block2 pos,block3 pos,block4 pos,block5 pos,block6 pos,block7 pos,block8 pos,block9 pos,block10 pos,block11 pos,block12 pos,block13 pos,block14 pos,block15 pos,block16 pos,block17 pos,block18 pos,block19 pos,block20 pos]

end Seven.TwoOpen.B1
