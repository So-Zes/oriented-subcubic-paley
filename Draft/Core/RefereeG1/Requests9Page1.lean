module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_92

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page1

open GateSheet GateBits

def codes : List Nat := [9482, 362, 2306, 6680, 2468, 6842, 8786, 1064, 2522, 6896, 3008, 7382, 8840, 3170, 7544, 9002, 9488, 2540, 6914, 8858, 9020, 3242, 7616, 9074, 9560, 9722, 358, 844, 6676, 1006, 2464, 6838, 2950, 7324, 8782, 1060, 6892, 7378, 3166, 7540]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 9482) P1711 W1711 B1711
      (by decide +kernel) (by decide +kernel) rfl T1711),
    Or.inl (PublishedFull.of_table (stencil models[9]! 362) P1712 W1712 B1712
      (by decide +kernel) (by decide +kernel) rfl T1712),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2306) P1713 W1713 B1713
      (by decide +kernel) (by decide +kernel) rfl T1713),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6680) P1714 W1714 B1714
      (by decide +kernel) (by decide +kernel) rfl T1714),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2468) P1715 W1715 B1715
      (by decide +kernel) (by decide +kernel) rfl T1715),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6842) P1716 W1716 B1716
      (by decide +kernel) (by decide +kernel) rfl T1716),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8786) P1717 W1717 B1717
      (by decide +kernel) (by decide +kernel) rfl T1717),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1064) P1718 W1718 B1718
      (by decide +kernel) (by decide +kernel) rfl T1718),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2522) P1719 W1719 B1719
      (by decide +kernel) (by decide +kernel) rfl T1719),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6896) P1720 W1720 B1720
      (by decide +kernel) (by decide +kernel) rfl T1720),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3008) P1721 W1721 B1721
      (by decide +kernel) (by decide +kernel) rfl T1721),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7382) P1722 W1722 B1722
      (by decide +kernel) (by decide +kernel) rfl T1722),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8840) P1723 W1723 B1723
      (by decide +kernel) (by decide +kernel) rfl T1723),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3170) P1724 W1724 B1724
      (by decide +kernel) (by decide +kernel) rfl T1724),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7544) P1725 W1725 B1725
      (by decide +kernel) (by decide +kernel) rfl T1725),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9002) P1726 W1726 B1726
      (by decide +kernel) (by decide +kernel) rfl T1726),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9488) P1727 W1727 B1727
      (by decide +kernel) (by decide +kernel) rfl T1727),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2540) P1728 W1728 B1728
      (by decide +kernel) (by decide +kernel) rfl T1728),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6914) P1729 W1729 B1729
      (by decide +kernel) (by decide +kernel) rfl T1729),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8858) P1730 W1730 B1730
      (by decide +kernel) (by decide +kernel) rfl T1730),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9020) P1731 W1731 B1731
      (by decide +kernel) (by decide +kernel) rfl T1731),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3242) P1732 W1732 B1732
      (by decide +kernel) (by decide +kernel) rfl T1732),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7616) P1733 W1733 B1733
      (by decide +kernel) (by decide +kernel) rfl T1733),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9074) P1734 W1734 B1734
      (by decide +kernel) (by decide +kernel) rfl T1734),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9560) P1735 W1735 B1735
      (by decide +kernel) (by decide +kernel) rfl T1735),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9722) P1736 W1736 B1736
      (by decide +kernel) (by decide +kernel) rfl T1736),
    Or.inl (PublishedFull.of_table (stencil models[9]! 358) P1737 W1737 B1737
      (by decide +kernel) (by decide +kernel) rfl T1737),
    Or.inl (PublishedFull.of_table (stencil models[9]! 844) P1738 W1738 B1738
      (by decide +kernel) (by decide +kernel) rfl T1738),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6676) P1739 W1739 B1739
      (by decide +kernel) (by decide +kernel) rfl T1739),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1006) P1740 W1740 B1740
      (by decide +kernel) (by decide +kernel) rfl T1740),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2464) P1741 W1741 B1741
      (by decide +kernel) (by decide +kernel) rfl T1741),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6838) P1742 W1742 B1742
      (by decide +kernel) (by decide +kernel) rfl T1742),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2950) P1743 W1743 B1743
      (by decide +kernel) (by decide +kernel) rfl T1743),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7324) P1744 W1744 B1744
      (by decide +kernel) (by decide +kernel) rfl T1744),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8782) P1745 W1745 B1745
      (by decide +kernel) (by decide +kernel) rfl T1745),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1060) P1746 W1746 B1746
      (by decide +kernel) (by decide +kernel) rfl T1746),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6892) P1747 W1747 B1747
      (by decide +kernel) (by decide +kernel) rfl T1747),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7378) P1748 W1748 B1748
      (by decide +kernel) (by decide +kernel) rfl T1748),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3166) P1749 W1749 B1749
      (by decide +kernel) (by decide +kernel) rfl T1749),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7540) P1750 W1750 B1750
      (by decide +kernel) (by decide +kernel) rfl T1750),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page1
