module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_06

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests0Page3

open GateSheet GateBits

def codes : List Nat := [477, 478, 559, 694, 703]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[0]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[0]! 477) P120 W120 B120
      (by decide +kernel) (by decide +kernel) rfl T120),
    Or.inl (PublishedFull.of_table (stencil models[0]! 478) P121 W121 B121
      (by decide +kernel) (by decide +kernel) rfl T121),
    Or.inl (PublishedFull.of_table (stencil models[0]! 559) P122 W122 B122
      (by decide +kernel) (by decide +kernel) rfl T122),
    Or.inl (PublishedFull.of_table (stencil models[0]! 694) P123 W123 B123
      (by decide +kernel) (by decide +kernel) rfl T123),
    Or.inl (PublishedFull.of_table (stencil models[0]! 703) P124 W124 B124
      (by decide +kernel) (by decide +kernel) rfl T124),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests0Page3
