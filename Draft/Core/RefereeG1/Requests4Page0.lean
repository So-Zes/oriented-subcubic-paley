module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_45

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests4Page0

open GateSheet GateBits

def codes : List Nat := [13178, 1626, 4878]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[4]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[4]! 13178) P773 W773 B773
      (by decide +kernel) (by decide +kernel) rfl T773),
    Or.inl (PublishedFull.of_table (stencil models[4]! 1626) P774 W774 B774
      (by decide +kernel) (by decide +kernel) rfl T774),
    Or.inl (PublishedFull.of_table (stencil models[4]! 4878) P775 W775 B775
      (by decide +kernel) (by decide +kernel) rfl T775),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests4Page0
