module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_44
public import Draft.Parts.Tables.GateG1_45

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page10

open GateSheet GateBits

def codes : List Nat := [1946, 4862, 78, 186, 510, 1482, 4398, 222, 546, 1626, 4542, 1950, 4866, 1530, 4446, 1638, 4554, 1962, 4878, 1674, 4590, 1998, 4914]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Published.Row.of_plan (stencil models[3]! 1946) P750 W750 B750 S750
      (by decide +kernel) (by decide +kernel) T750 plan750 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4862) P751 W751 B751 S751
      (by decide +kernel) (by decide +kernel) T751 plan751 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 78) P752 W752 B752
      (by decide +kernel) (by decide +kernel) rfl T752),
    Or.inl (PublishedFull.of_table (stencil models[3]! 186) P753 W753 B753
      (by decide +kernel) (by decide +kernel) rfl T753),
    Published.Row.of_plan (stencil models[3]! 510) P754 W754 B754 S754
      (by decide +kernel) (by decide +kernel) T754 plan754 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1482) P755 W755 B755 S755
      (by decide +kernel) (by decide +kernel) T755 plan755 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4398) P756 W756 B756
      (by decide +kernel) (by decide +kernel) rfl T756),
    Published.Row.of_plan (stencil models[3]! 222) P757 W757 B757 S757
      (by decide +kernel) (by decide +kernel) T757 plan757 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 546) P758 W758 B758 S758
      (by decide +kernel) (by decide +kernel) T758 plan758 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1626) P759 W759 B759
      (by decide +kernel) (by decide +kernel) rfl T759),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4542) P760 W760 B760
      (by decide +kernel) (by decide +kernel) rfl T760),
    Published.Row.of_plan (stencil models[3]! 1950) P761 W761 B761 S761
      (by decide +kernel) (by decide +kernel) T761 plan761 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4866) P762 W762 B762
      (by decide +kernel) (by decide +kernel) rfl T762),
    Published.Row.of_plan (stencil models[3]! 1530) P763 W763 B763 S763
      (by decide +kernel) (by decide +kernel) T763 plan763 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4446) P764 W764 B764
      (by decide +kernel) (by decide +kernel) rfl T764),
    Published.Row.of_plan (stencil models[3]! 1638) P765 W765 B765 S765
      (by decide +kernel) (by decide +kernel) T765 plan765 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4554) P766 W766 B766 S766
      (by decide +kernel) (by decide +kernel) T766 plan766 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1962) P767 W767 B767 S767
      (by decide +kernel) (by decide +kernel) T767 plan767 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4878) P768 W768 B768 S768
      (by decide +kernel) (by decide +kernel) T768 plan768 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1674) P769 W769 B769 S769
      (by decide +kernel) (by decide +kernel) T769 plan769 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4590) P770 W770 B770 S770
      (by decide +kernel) (by decide +kernel) T770 plan770 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1998) P771 W771 B771 S771
      (by decide +kernel) (by decide +kernel) T771 plan771 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4914) P772 W772 B772 S772
      (by decide +kernel) (by decide +kernel) T772 plan772 (by decide +kernel),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page10
