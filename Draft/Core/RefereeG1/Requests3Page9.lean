module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_42
public import Draft.Parts.Tables.GateG1_43
public import Draft.Parts.Tables.GateG1_44

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page9

open GateSheet GateBits

def codes : List Nat := [543, 1269, 2727, 1513, 1521, 1593, 1755, 4429, 4437, 4509, 4671, 1621, 1623, 1629, 1647, 4537, 4539, 4545, 4563, 1945, 1947, 1953, 1971, 4861, 4863, 4869, 4887, 26, 62, 1466, 4382, 74, 182, 506, 218, 542, 1514, 4430, 1622, 4538]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Published.Row.of_plan (stencil models[3]! 543) P710 W710 B710 S710
      (by decide +kernel) (by decide +kernel) T710 plan710 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1269) P711 W711 B711
      (by decide +kernel) (by decide +kernel) rfl T711),
    Published.Row.of_plan (stencil models[3]! 2727) P712 W712 B712 S712
      (by decide +kernel) (by decide +kernel) T712 plan712 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1513) P713 W713 B713 S713
      (by decide +kernel) (by decide +kernel) T713 plan713 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1521) P714 W714 B714
      (by decide +kernel) (by decide +kernel) rfl T714),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1593) P715 W715 B715
      (by decide +kernel) (by decide +kernel) rfl T715),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1755) P716 W716 B716
      (by decide +kernel) (by decide +kernel) rfl T716),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4429) P717 W717 B717
      (by decide +kernel) (by decide +kernel) rfl T717),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4437) P718 W718 B718
      (by decide +kernel) (by decide +kernel) rfl T718),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4509) P719 W719 B719
      (by decide +kernel) (by decide +kernel) rfl T719),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4671) P720 W720 B720
      (by decide +kernel) (by decide +kernel) rfl T720),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1621) P721 W721 B721
      (by decide +kernel) (by decide +kernel) rfl T721),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1623) P722 W722 B722
      (by decide +kernel) (by decide +kernel) rfl T722),
    Published.Row.of_plan (stencil models[3]! 1629) P723 W723 B723 S723
      (by decide +kernel) (by decide +kernel) T723 plan723 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1647) P724 W724 B724
      (by decide +kernel) (by decide +kernel) rfl T724),
    Published.Row.of_plan (stencil models[3]! 4537) P725 W725 B725 S725
      (by decide +kernel) (by decide +kernel) T725 plan725 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4539) P726 W726 B726
      (by decide +kernel) (by decide +kernel) rfl T726),
    Published.Row.of_plan (stencil models[3]! 4545) P727 W727 B727 S727
      (by decide +kernel) (by decide +kernel) T727 plan727 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4563) P728 W728 B728 S728
      (by decide +kernel) (by decide +kernel) T728 plan728 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1945) P729 W729 B729
      (by decide +kernel) (by decide +kernel) rfl T729),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1947) P730 W730 B730
      (by decide +kernel) (by decide +kernel) rfl T730),
    Published.Row.of_plan (stencil models[3]! 1953) P731 W731 B731 S731
      (by decide +kernel) (by decide +kernel) T731 plan731 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1971) P732 W732 B732
      (by decide +kernel) (by decide +kernel) rfl T732),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4861) P733 W733 B733
      (by decide +kernel) (by decide +kernel) rfl T733),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4863) P734 W734 B734
      (by decide +kernel) (by decide +kernel) rfl T734),
    Published.Row.of_plan (stencil models[3]! 4869) P735 W735 B735 S735
      (by decide +kernel) (by decide +kernel) T735 plan735 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4887) P736 W736 B736
      (by decide +kernel) (by decide +kernel) rfl T736),
    Or.inl (PublishedFull.of_table (stencil models[3]! 26) P737 W737 B737
      (by decide +kernel) (by decide +kernel) rfl T737),
    Or.inl (PublishedFull.of_table (stencil models[3]! 62) P738 W738 B738
      (by decide +kernel) (by decide +kernel) rfl T738),
    Published.Row.of_plan (stencil models[3]! 1466) P739 W739 B739 S739
      (by decide +kernel) (by decide +kernel) T739 plan739 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4382) P740 W740 B740 S740
      (by decide +kernel) (by decide +kernel) T740 plan740 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 74) P741 W741 B741
      (by decide +kernel) (by decide +kernel) rfl T741),
    Or.inl (PublishedFull.of_table (stencil models[3]! 182) P742 W742 B742
      (by decide +kernel) (by decide +kernel) rfl T742),
    Published.Row.of_plan (stencil models[3]! 506) P743 W743 B743 S743
      (by decide +kernel) (by decide +kernel) T743 plan743 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 218) P744 W744 B744 S744
      (by decide +kernel) (by decide +kernel) T744 plan744 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 542) P745 W745 B745 S745
      (by decide +kernel) (by decide +kernel) T745 plan745 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1514) P746 W746 B746 S746
      (by decide +kernel) (by decide +kernel) T746 plan746 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4430) P747 W747 B747 S747
      (by decide +kernel) (by decide +kernel) T747 plan747 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1622) P748 W748 B748 S748
      (by decide +kernel) (by decide +kernel) T748 plan748 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4538) P749 W749 B749 S749
      (by decide +kernel) (by decide +kernel) T749 plan749 (by decide +kernel),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page9
