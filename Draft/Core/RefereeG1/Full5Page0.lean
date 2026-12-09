module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_45

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full5Page0

open GateSheet GateBits

def codes : List Nat := [13178, 1626, 4878]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[5]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[5]! 13178) P776 W776 B776
      (by decide +kernel) (by decide +kernel) rfl T776,
    PublishedFull.of_table (stencil models[5]! 1626) P777 W777 B777
      (by decide +kernel) (by decide +kernel) rfl T777,
    PublishedFull.of_table (stencil models[5]! 4878) P778 W778 B778
      (by decide +kernel) (by decide +kernel) rfl T778,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full5Page0
