module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_80
public import Draft.Parts.Tables.GateG1_81
public import Draft.Parts.Tables.GateG1_82
public import Draft.Parts.Tables.GateG1_83
public import Draft.Parts.Tables.GateG1_84
public import Draft.Parts.Tables.GateG1_85
public import Draft.Parts.Tables.GateG1_86
public import Draft.Parts.Tables.GateG1_87
public import Draft.Parts.Tables.GateG1_88
public import Draft.Parts.Tables.GateG1_89
public import Draft.Parts.Tables.GateG1_90
public import Draft.Parts.Tables.GateG1_91
public import Draft.Parts.Tables.GateG1_92

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page19

open GateSheet GateBits

def codes : List Nat := [13789, 6012, 6013, 14760, 14761, 17676, 17677, 5077, 13825, 6048, 6049, 14796, 14797, 17712, 17713, 6480, 6481, 15228, 15229, 18144, 18145, 19117]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 13789) P1649 W1649 B1649
      (by decide +kernel) (by decide +kernel) rfl T1649,
    PublishedFull.of_table (stencil models[8]! 6012) P1650 W1650 B1650
      (by decide +kernel) (by decide +kernel) rfl T1650,
    PublishedFull.of_table (stencil models[8]! 6013) P1651 W1651 B1651
      (by decide +kernel) (by decide +kernel) rfl T1651,
    PublishedFull.of_table (stencil models[8]! 14760) P1652 W1652 B1652
      (by decide +kernel) (by decide +kernel) rfl T1652,
    PublishedFull.of_table (stencil models[8]! 14761) P1653 W1653 B1653
      (by decide +kernel) (by decide +kernel) rfl T1653,
    PublishedFull.of_table (stencil models[8]! 17676) P1654 W1654 B1654
      (by decide +kernel) (by decide +kernel) rfl T1654,
    PublishedFull.of_table (stencil models[8]! 17677) P1655 W1655 B1655
      (by decide +kernel) (by decide +kernel) rfl T1655,
    PublishedFull.of_table (stencil models[8]! 5077) P1656 W1656 B1656
      (by decide +kernel) (by decide +kernel) rfl T1656,
    PublishedFull.of_table (stencil models[8]! 13825) P1657 W1657 B1657
      (by decide +kernel) (by decide +kernel) rfl T1657,
    PublishedFull.of_table (stencil models[8]! 6048) P1658 W1658 B1658
      (by decide +kernel) (by decide +kernel) rfl T1658,
    PublishedFull.of_table (stencil models[8]! 6049) P1659 W1659 B1659
      (by decide +kernel) (by decide +kernel) rfl T1659,
    PublishedFull.of_table (stencil models[8]! 14796) P1660 W1660 B1660
      (by decide +kernel) (by decide +kernel) rfl T1660,
    PublishedFull.of_table (stencil models[8]! 14797) P1661 W1661 B1661
      (by decide +kernel) (by decide +kernel) rfl T1661,
    PublishedFull.of_table (stencil models[8]! 17712) P1662 W1662 B1662
      (by decide +kernel) (by decide +kernel) rfl T1662,
    PublishedFull.of_table (stencil models[8]! 17713) P1663 W1663 B1663
      (by decide +kernel) (by decide +kernel) rfl T1663,
    PublishedFull.of_table (stencil models[8]! 6480) P1664 W1664 B1664
      (by decide +kernel) (by decide +kernel) rfl T1664,
    PublishedFull.of_table (stencil models[8]! 6481) P1665 W1665 B1665
      (by decide +kernel) (by decide +kernel) rfl T1665,
    PublishedFull.of_table (stencil models[8]! 15228) P1666 W1666 B1666
      (by decide +kernel) (by decide +kernel) rfl T1666,
    PublishedFull.of_table (stencil models[8]! 15229) P1667 W1667 B1667
      (by decide +kernel) (by decide +kernel) rfl T1667,
    PublishedFull.of_table (stencil models[8]! 18144) P1668 W1668 B1668
      (by decide +kernel) (by decide +kernel) rfl T1668,
    PublishedFull.of_table (stencil models[8]! 18145) P1669 W1669 B1669
      (by decide +kernel) (by decide +kernel) rfl T1669,
    PublishedFull.of_table (stencil models[8]! 19117) P1670 W1670 B1670
      (by decide +kernel) (by decide +kernel) rfl T1670,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page19
