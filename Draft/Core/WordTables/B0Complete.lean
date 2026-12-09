module

public import Draft.Core.WordTables.B0Rows0

@[expose] public section

/-! Every state in the B family at port 0 is certified. -/

namespace Seven.TwoOpen.B0

theorem all_rows (i : Index 0) : ∃ u v, RowCheck 0 profiles i u v := by
  have bound : i.val < 164 := i.isLt
  let pos : Fin 224 := ⟨i.val%224,Nat.mod_lt _ (by decide)⟩
  let b : Fin 1 := ⟨i.val/224,by omega⟩
  have eq : index 0 (224*b.val+pos.val) = i := by
    apply Fin.ext
    change (224*(i.val/224)+i.val%224)%164 = i.val
    omega
  suffices batches : ∀ k : Fin 1, ∃ u v, RowCheck 0 profiles (index 0 (224*k.val+pos.val)) u v by
    simpa only [eq] using batches b
  intro k
  fin_cases k
  exacts [block0 pos]

end Seven.TwoOpen.B0
