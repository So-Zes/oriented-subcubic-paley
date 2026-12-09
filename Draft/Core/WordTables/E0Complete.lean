module

public import Draft.Core.WordTables.E0Rows0
public import Draft.Core.WordTables.E0Rows1
public import Draft.Core.WordTables.E0Rows2
public import Draft.Core.WordTables.E0Rows3
public import Draft.Core.WordTables.E0Rows4
public import Draft.Core.WordTables.E0Rows5
public import Draft.Core.WordTables.E0Rows6
public import Draft.Core.WordTables.E0Rows7
public import Draft.Core.WordTables.E0Rows8
public import Draft.Core.WordTables.E0Rows9
public import Draft.Core.WordTables.E0Rows10
public import Draft.Core.WordTables.E0Rows11
public import Draft.Core.WordTables.E0Rows12
public import Draft.Core.WordTables.E0Rows13
public import Draft.Core.WordTables.E0Rows14
public import Draft.Core.WordTables.E0Rows15
public import Draft.Core.WordTables.E0Rows16
public import Draft.Core.WordTables.E0Rows17

@[expose] public section

/-! Every state in the E family at port 0 is certified. -/

namespace Seven.TwoOpen.E0

theorem all_rows (i : Index 2) : ∃ u v, RowCheck 2 profiles i u v := by
  have bound : i.val < 3903 := i.isLt
  let pos : Fin 224 := ⟨i.val%224,Nat.mod_lt _ (by decide)⟩
  let b : Fin 18 := ⟨i.val/224,by omega⟩
  have eq : index 2 (224*b.val+pos.val) = i := by
    apply Fin.ext
    change (224*(i.val/224)+i.val%224)%3903 = i.val
    omega
  suffices batches : ∀ k : Fin 18, ∃ u v, RowCheck 2 profiles (index 2 (224*k.val+pos.val)) u v by
    simpa only [eq] using batches b
  intro k
  fin_cases k
  exacts [block0 pos,block1 pos,block2 pos,block3 pos,block4 pos,block5 pos,block6 pos,block7 pos,block8 pos,block9 pos,block10 pos,block11 pos,block12 pos,block13 pos,block14 pos,block15 pos,block16 pos,block17 pos]

end Seven.TwoOpen.E0
