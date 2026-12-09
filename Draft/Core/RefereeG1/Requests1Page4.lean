module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests1Page4

open GateSheet GateBits

def codes : List Nat := [1638, 702, 1674]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[1]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[1]! 1638) P285 W285 B285
      (by decide +kernel) (by decide +kernel) rfl T285),
    Or.inl (PublishedFull.of_table (stencil models[1]! 702) P286 W286 B286
      (by decide +kernel) (by decide +kernel) rfl T286),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1674) P287 W287 B287
      (by decide +kernel) (by decide +kernel) rfl T287),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests1Page4
