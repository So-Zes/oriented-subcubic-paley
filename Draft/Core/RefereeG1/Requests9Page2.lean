module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_92

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page2

open GateSheet GateBits

def codes : List Nat := [8998, 9484, 370, 856, 2314, 6688, 1018, 2476, 2962, 7336, 8794, 1072, 2530, 3016, 7390, 8848, 3178, 9496, 148, 310, 2254, 6628, 2326, 6700, 2488, 6862, 8806, 2332, 6706, 2494, 6868, 8812, 8884, 9046, 202, 418, 904, 6736, 922, 6754]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 8998) P1751 W1751 B1751
      (by decide +kernel) (by decide +kernel) rfl T1751),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9484) P1752 W1752 B1752
      (by decide +kernel) (by decide +kernel) rfl T1752),
    Or.inl (PublishedFull.of_table (stencil models[9]! 370) P1753 W1753 B1753
      (by decide +kernel) (by decide +kernel) rfl T1753),
    Or.inl (PublishedFull.of_table (stencil models[9]! 856) P1754 W1754 B1754
      (by decide +kernel) (by decide +kernel) rfl T1754),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2314) P1755 W1755 B1755
      (by decide +kernel) (by decide +kernel) rfl T1755),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6688) P1756 W1756 B1756
      (by decide +kernel) (by decide +kernel) rfl T1756),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1018) P1757 W1757 B1757
      (by decide +kernel) (by decide +kernel) rfl T1757),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2476) P1758 W1758 B1758
      (by decide +kernel) (by decide +kernel) rfl T1758),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2962) P1759 W1759 B1759
      (by decide +kernel) (by decide +kernel) rfl T1759),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7336) P1760 W1760 B1760
      (by decide +kernel) (by decide +kernel) rfl T1760),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8794) P1761 W1761 B1761
      (by decide +kernel) (by decide +kernel) rfl T1761),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1072) P1762 W1762 B1762
      (by decide +kernel) (by decide +kernel) rfl T1762),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2530) P1763 W1763 B1763
      (by decide +kernel) (by decide +kernel) rfl T1763),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3016) P1764 W1764 B1764
      (by decide +kernel) (by decide +kernel) rfl T1764),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7390) P1765 W1765 B1765
      (by decide +kernel) (by decide +kernel) rfl T1765),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8848) P1766 W1766 B1766
      (by decide +kernel) (by decide +kernel) rfl T1766),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3178) P1767 W1767 B1767
      (by decide +kernel) (by decide +kernel) rfl T1767),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9496) P1768 W1768 B1768
      (by decide +kernel) (by decide +kernel) rfl T1768),
    Or.inl (PublishedFull.of_table (stencil models[9]! 148) P1769 W1769 B1769
      (by decide +kernel) (by decide +kernel) rfl T1769),
    Or.inl (PublishedFull.of_table (stencil models[9]! 310) P1770 W1770 B1770
      (by decide +kernel) (by decide +kernel) rfl T1770),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2254) P1771 W1771 B1771
      (by decide +kernel) (by decide +kernel) rfl T1771),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6628) P1772 W1772 B1772
      (by decide +kernel) (by decide +kernel) rfl T1772),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2326) P1773 W1773 B1773
      (by decide +kernel) (by decide +kernel) rfl T1773),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6700) P1774 W1774 B1774
      (by decide +kernel) (by decide +kernel) rfl T1774),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2488) P1775 W1775 B1775
      (by decide +kernel) (by decide +kernel) rfl T1775),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6862) P1776 W1776 B1776
      (by decide +kernel) (by decide +kernel) rfl T1776),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8806) P1777 W1777 B1777
      (by decide +kernel) (by decide +kernel) rfl T1777),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2332) P1778 W1778 B1778
      (by decide +kernel) (by decide +kernel) rfl T1778),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6706) P1779 W1779 B1779
      (by decide +kernel) (by decide +kernel) rfl T1779),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2494) P1780 W1780 B1780
      (by decide +kernel) (by decide +kernel) rfl T1780),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6868) P1781 W1781 B1781
      (by decide +kernel) (by decide +kernel) rfl T1781),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8812) P1782 W1782 B1782
      (by decide +kernel) (by decide +kernel) rfl T1782),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8884) P1783 W1783 B1783
      (by decide +kernel) (by decide +kernel) rfl T1783),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9046) P1784 W1784 B1784
      (by decide +kernel) (by decide +kernel) rfl T1784),
    Or.inl (PublishedFull.of_table (stencil models[9]! 202) P1785 W1785 B1785
      (by decide +kernel) (by decide +kernel) rfl T1785),
    Or.inl (PublishedFull.of_table (stencil models[9]! 418) P1786 W1786 B1786
      (by decide +kernel) (by decide +kernel) rfl T1786),
    Or.inl (PublishedFull.of_table (stencil models[9]! 904) P1787 W1787 B1787
      (by decide +kernel) (by decide +kernel) rfl T1787),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6736) P1788 W1788 B1788
      (by decide +kernel) (by decide +kernel) rfl T1788),
    Or.inl (PublishedFull.of_table (stencil models[9]! 922) P1789 W1789 B1789
      (by decide +kernel) (by decide +kernel) rfl T1789),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6754) P1790 W1790 B1790
      (by decide +kernel) (by decide +kernel) rfl T1790),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page2
