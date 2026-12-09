module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_45

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests7Page0

open GateSheet GateBits

def codes : List Nat := [236927, 199019, 236283, 67803, 179379, 61497, 196893, 27027, 178041, 20817, 66105, 26811, 60589, 8127, 24067, 10947, 15555, 14121, 41581, 39717, 118831, 118353, 354379, 354331, 119558, 43742, 354462, 17502, 354366, 118602, 14634, 40014]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[7]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[7]! 236927) P781 W781 B781
      (by decide +kernel) (by decide +kernel) rfl T781),
    Or.inl (PublishedFull.of_table (stencil models[7]! 199019) P782 W782 B782
      (by decide +kernel) (by decide +kernel) rfl T782),
    Or.inl (PublishedFull.of_table (stencil models[7]! 236283) P783 W783 B783
      (by decide +kernel) (by decide +kernel) rfl T783),
    Or.inl (PublishedFull.of_table (stencil models[7]! 67803) P784 W784 B784
      (by decide +kernel) (by decide +kernel) rfl T784),
    Or.inl (PublishedFull.of_table (stencil models[7]! 179379) P785 W785 B785
      (by decide +kernel) (by decide +kernel) rfl T785),
    Or.inl (PublishedFull.of_table (stencil models[7]! 61497) P786 W786 B786
      (by decide +kernel) (by decide +kernel) rfl T786),
    Or.inl (PublishedFull.of_table (stencil models[7]! 196893) P787 W787 B787
      (by decide +kernel) (by decide +kernel) rfl T787),
    Or.inl (PublishedFull.of_table (stencil models[7]! 27027) P788 W788 B788
      (by decide +kernel) (by decide +kernel) rfl T788),
    Or.inl (PublishedFull.of_table (stencil models[7]! 178041) P789 W789 B789
      (by decide +kernel) (by decide +kernel) rfl T789),
    Or.inl (PublishedFull.of_table (stencil models[7]! 20817) P790 W790 B790
      (by decide +kernel) (by decide +kernel) rfl T790),
    Or.inl (PublishedFull.of_table (stencil models[7]! 66105) P791 W791 B791
      (by decide +kernel) (by decide +kernel) rfl T791),
    Or.inl (PublishedFull.of_table (stencil models[7]! 26811) P792 W792 B792
      (by decide +kernel) (by decide +kernel) rfl T792),
    Or.inl (PublishedFull.of_table (stencil models[7]! 60589) P793 W793 B793
      (by decide +kernel) (by decide +kernel) rfl T793),
    Or.inl (PublishedFull.of_table (stencil models[7]! 8127) P794 W794 B794
      (by decide +kernel) (by decide +kernel) rfl T794),
    Or.inl (PublishedFull.of_table (stencil models[7]! 24067) P795 W795 B795
      (by decide +kernel) (by decide +kernel) rfl T795),
    Or.inl (PublishedFull.of_table (stencil models[7]! 10947) P796 W796 B796
      (by decide +kernel) (by decide +kernel) rfl T796),
    Or.inl (PublishedFull.of_table (stencil models[7]! 15555) P797 W797 B797
      (by decide +kernel) (by decide +kernel) rfl T797),
    Or.inl (PublishedFull.of_table (stencil models[7]! 14121) P798 W798 B798
      (by decide +kernel) (by decide +kernel) rfl T798),
    Or.inl (PublishedFull.of_table (stencil models[7]! 41581) P799 W799 B799
      (by decide +kernel) (by decide +kernel) rfl T799),
    Or.inl (PublishedFull.of_table (stencil models[7]! 39717) P800 W800 B800
      (by decide +kernel) (by decide +kernel) rfl T800),
    Or.inl (PublishedFull.of_table (stencil models[7]! 118831) P801 W801 B801
      (by decide +kernel) (by decide +kernel) rfl T801),
    Or.inl (PublishedFull.of_table (stencil models[7]! 118353) P802 W802 B802
      (by decide +kernel) (by decide +kernel) rfl T802),
    Or.inl (PublishedFull.of_table (stencil models[7]! 354379) P803 W803 B803
      (by decide +kernel) (by decide +kernel) rfl T803),
    Or.inl (PublishedFull.of_table (stencil models[7]! 354331) P804 W804 B804
      (by decide +kernel) (by decide +kernel) rfl T804),
    Or.inl (PublishedFull.of_table (stencil models[7]! 119558) P805 W805 B805
      (by decide +kernel) (by decide +kernel) rfl T805),
    Or.inl (PublishedFull.of_table (stencil models[7]! 43742) P806 W806 B806
      (by decide +kernel) (by decide +kernel) rfl T806),
    Or.inl (PublishedFull.of_table (stencil models[7]! 354462) P807 W807 B807
      (by decide +kernel) (by decide +kernel) rfl T807),
    Or.inl (PublishedFull.of_table (stencil models[7]! 17502) P808 W808 B808
      (by decide +kernel) (by decide +kernel) rfl T808),
    Or.inl (PublishedFull.of_table (stencil models[7]! 354366) P809 W809 B809
      (by decide +kernel) (by decide +kernel) rfl T809),
    Or.inl (PublishedFull.of_table (stencil models[7]! 118602) P810 W810 B810
      (by decide +kernel) (by decide +kernel) rfl T810),
    Or.inl (PublishedFull.of_table (stencil models[7]! 14634) P811 W811 B811
      (by decide +kernel) (by decide +kernel) rfl T811),
    Or.inl (PublishedFull.of_table (stencil models[7]! 40014) P812 W812 B812
      (by decide +kernel) (by decide +kernel) rfl T812),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests7Page0
