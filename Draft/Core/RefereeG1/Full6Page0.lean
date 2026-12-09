module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_45

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full6Page0

open GateSheet GateBits

def codes : List Nat := [13290, 13194]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[6]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[6]! 13290) P779 W779 B779
      (by decide +kernel) (by decide +kernel) rfl T779,
    PublishedFull.of_table (stencil models[6]! 13194) P780 W780 B780
      (by decide +kernel) (by decide +kernel) rfl T780,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full6Page0
