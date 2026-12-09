module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_40
public import Draft.Parts.Tables.GateG1_41

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page7

open GateSheet GateBits

def codes : List Nat := [2195, 23, 47, 101, 263, 56, 59, 65, 137, 299, 785, 2243, 173, 191, 893, 2351, 497, 515, 1217, 2675, 1463, 1487, 1541, 1703, 4379, 4403, 4457, 4619, 24, 25, 51, 105, 267, 753, 2211, 61, 69, 141, 303, 177]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 2195) P630 W630 B630
      (by decide +kernel) (by decide +kernel) rfl T630),
    Or.inl (PublishedFull.of_table (stencil models[3]! 23) P631 W631 B631
      (by decide +kernel) (by decide +kernel) rfl T631),
    Or.inl (PublishedFull.of_table (stencil models[3]! 47) P632 W632 B632
      (by decide +kernel) (by decide +kernel) rfl T632),
    Or.inl (PublishedFull.of_table (stencil models[3]! 101) P633 W633 B633
      (by decide +kernel) (by decide +kernel) rfl T633),
    Or.inl (PublishedFull.of_table (stencil models[3]! 263) P634 W634 B634
      (by decide +kernel) (by decide +kernel) rfl T634),
    Or.inl (PublishedFull.of_table (stencil models[3]! 56) P635 W635 B635
      (by decide +kernel) (by decide +kernel) rfl T635),
    Or.inl (PublishedFull.of_table (stencil models[3]! 59) P636 W636 B636
      (by decide +kernel) (by decide +kernel) rfl T636),
    Or.inl (PublishedFull.of_table (stencil models[3]! 65) P637 W637 B637
      (by decide +kernel) (by decide +kernel) rfl T637),
    Or.inl (PublishedFull.of_table (stencil models[3]! 137) P638 W638 B638
      (by decide +kernel) (by decide +kernel) rfl T638),
    Or.inl (PublishedFull.of_table (stencil models[3]! 299) P639 W639 B639
      (by decide +kernel) (by decide +kernel) rfl T639),
    Or.inl (PublishedFull.of_table (stencil models[3]! 785) P640 W640 B640
      (by decide +kernel) (by decide +kernel) rfl T640),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2243) P641 W641 B641
      (by decide +kernel) (by decide +kernel) rfl T641),
    Or.inl (PublishedFull.of_table (stencil models[3]! 173) P642 W642 B642
      (by decide +kernel) (by decide +kernel) rfl T642),
    Or.inl (PublishedFull.of_table (stencil models[3]! 191) P643 W643 B643
      (by decide +kernel) (by decide +kernel) rfl T643),
    Or.inl (PublishedFull.of_table (stencil models[3]! 893) P644 W644 B644
      (by decide +kernel) (by decide +kernel) rfl T644),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2351) P645 W645 B645
      (by decide +kernel) (by decide +kernel) rfl T645),
    Or.inl (PublishedFull.of_table (stencil models[3]! 497) P646 W646 B646
      (by decide +kernel) (by decide +kernel) rfl T646),
    Published.Row.of_plan (stencil models[3]! 515) P647 W647 B647 S647
      (by decide +kernel) (by decide +kernel) T647 plan647 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1217) P648 W648 B648
      (by decide +kernel) (by decide +kernel) rfl T648),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2675) P649 W649 B649
      (by decide +kernel) (by decide +kernel) rfl T649),
    Published.Row.of_plan (stencil models[3]! 1463) P650 W650 B650 S650
      (by decide +kernel) (by decide +kernel) T650 plan650 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1487) P651 W651 B651 S651
      (by decide +kernel) (by decide +kernel) T651 plan651 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1541) P652 W652 B652 S652
      (by decide +kernel) (by decide +kernel) T652 plan652 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1703) P653 W653 B653
      (by decide +kernel) (by decide +kernel) rfl T653),
    Published.Row.of_plan (stencil models[3]! 4379) P654 W654 B654 S654
      (by decide +kernel) (by decide +kernel) T654 plan654 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4403) P655 W655 B655
      (by decide +kernel) (by decide +kernel) rfl T655),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4457) P656 W656 B656
      (by decide +kernel) (by decide +kernel) rfl T656),
    Published.Row.of_plan (stencil models[3]! 4619) P657 W657 B657 S657
      (by decide +kernel) (by decide +kernel) T657 plan657 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 24) P658 W658 B658
      (by decide +kernel) (by decide +kernel) rfl T658),
    Or.inl (PublishedFull.of_table (stencil models[3]! 25) P659 W659 B659
      (by decide +kernel) (by decide +kernel) rfl T659),
    Or.inl (PublishedFull.of_table (stencil models[3]! 51) P660 W660 B660
      (by decide +kernel) (by decide +kernel) rfl T660),
    Or.inl (PublishedFull.of_table (stencil models[3]! 105) P661 W661 B661
      (by decide +kernel) (by decide +kernel) rfl T661),
    Or.inl (PublishedFull.of_table (stencil models[3]! 267) P662 W662 B662
      (by decide +kernel) (by decide +kernel) rfl T662),
    Or.inl (PublishedFull.of_table (stencil models[3]! 753) P663 W663 B663
      (by decide +kernel) (by decide +kernel) rfl T663),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2211) P664 W664 B664
      (by decide +kernel) (by decide +kernel) rfl T664),
    Or.inl (PublishedFull.of_table (stencil models[3]! 61) P665 W665 B665
      (by decide +kernel) (by decide +kernel) rfl T665),
    Or.inl (PublishedFull.of_table (stencil models[3]! 69) P666 W666 B666
      (by decide +kernel) (by decide +kernel) rfl T666),
    Or.inl (PublishedFull.of_table (stencil models[3]! 141) P667 W667 B667
      (by decide +kernel) (by decide +kernel) rfl T667),
    Or.inl (PublishedFull.of_table (stencil models[3]! 303) P668 W668 B668
      (by decide +kernel) (by decide +kernel) rfl T668),
    Or.inl (PublishedFull.of_table (stencil models[3]! 177) P669 W669 B669
      (by decide +kernel) (by decide +kernel) rfl T669),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page7
