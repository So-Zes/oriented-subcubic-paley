module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_92

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page3

open GateSheet GateBits

def codes : List Nat := [1138, 6970, 7456, 928, 2386, 6760, 1144, 2602, 6976, 3088, 7462, 8920, 3106, 7480, 8938, 3322, 7696, 9154, 9640, 526, 580, 1228, 2686, 1246, 2704, 7078, 1300, 2758, 7132, 3406, 7780, 9238, 1252, 2710, 1306, 2764, 3412, 3430, 7804, 9262]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 1138) P1791 W1791 B1791
      (by decide +kernel) (by decide +kernel) rfl T1791),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6970) P1792 W1792 B1792
      (by decide +kernel) (by decide +kernel) rfl T1792),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7456) P1793 W1793 B1793
      (by decide +kernel) (by decide +kernel) rfl T1793),
    Or.inl (PublishedFull.of_table (stencil models[9]! 928) P1794 W1794 B1794
      (by decide +kernel) (by decide +kernel) rfl T1794),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2386) P1795 W1795 B1795
      (by decide +kernel) (by decide +kernel) rfl T1795),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6760) P1796 W1796 B1796
      (by decide +kernel) (by decide +kernel) rfl T1796),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1144) P1797 W1797 B1797
      (by decide +kernel) (by decide +kernel) rfl T1797),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2602) P1798 W1798 B1798
      (by decide +kernel) (by decide +kernel) rfl T1798),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6976) P1799 W1799 B1799
      (by decide +kernel) (by decide +kernel) rfl T1799),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3088) P1800 W1800 B1800
      (by decide +kernel) (by decide +kernel) rfl T1800),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7462) P1801 W1801 B1801
      (by decide +kernel) (by decide +kernel) rfl T1801),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8920) P1802 W1802 B1802
      (by decide +kernel) (by decide +kernel) rfl T1802),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3106) P1803 W1803 B1803
      (by decide +kernel) (by decide +kernel) rfl T1803),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7480) P1804 W1804 B1804
      (by decide +kernel) (by decide +kernel) rfl T1804),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8938) P1805 W1805 B1805
      (by decide +kernel) (by decide +kernel) rfl T1805),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3322) P1806 W1806 B1806
      (by decide +kernel) (by decide +kernel) rfl T1806),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7696) P1807 W1807 B1807
      (by decide +kernel) (by decide +kernel) rfl T1807),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9154) P1808 W1808 B1808
      (by decide +kernel) (by decide +kernel) rfl T1808),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9640) P1809 W1809 B1809
      (by decide +kernel) (by decide +kernel) rfl T1809),
    Or.inl (PublishedFull.of_table (stencil models[9]! 526) P1810 W1810 B1810
      (by decide +kernel) (by decide +kernel) rfl T1810),
    Or.inl (PublishedFull.of_table (stencil models[9]! 580) P1811 W1811 B1811
      (by decide +kernel) (by decide +kernel) rfl T1811),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1228) P1812 W1812 B1812
      (by decide +kernel) (by decide +kernel) rfl T1812),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2686) P1813 W1813 B1813
      (by decide +kernel) (by decide +kernel) rfl T1813),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1246) P1814 W1814 B1814
      (by decide +kernel) (by decide +kernel) rfl T1814),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2704) P1815 W1815 B1815
      (by decide +kernel) (by decide +kernel) rfl T1815),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7078) P1816 W1816 B1816
      (by decide +kernel) (by decide +kernel) rfl T1816),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1300) P1817 W1817 B1817
      (by decide +kernel) (by decide +kernel) rfl T1817),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2758) P1818 W1818 B1818
      (by decide +kernel) (by decide +kernel) rfl T1818),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7132) P1819 W1819 B1819
      (by decide +kernel) (by decide +kernel) rfl T1819),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3406) P1820 W1820 B1820
      (by decide +kernel) (by decide +kernel) rfl T1820),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7780) P1821 W1821 B1821
      (by decide +kernel) (by decide +kernel) rfl T1821),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9238) P1822 W1822 B1822
      (by decide +kernel) (by decide +kernel) rfl T1822),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1252) P1823 W1823 B1823
      (by decide +kernel) (by decide +kernel) rfl T1823),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2710) P1824 W1824 B1824
      (by decide +kernel) (by decide +kernel) rfl T1824),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1306) P1825 W1825 B1825
      (by decide +kernel) (by decide +kernel) rfl T1825),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2764) P1826 W1826 B1826
      (by decide +kernel) (by decide +kernel) rfl T1826),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3412) P1827 W1827 B1827
      (by decide +kernel) (by decide +kernel) rfl T1827),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3430) P1828 W1828 B1828
      (by decide +kernel) (by decide +kernel) rfl T1828),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7804) P1829 W1829 B1829
      (by decide +kernel) (by decide +kernel) rfl T1829),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9262) P1830 W1830 B1830
      (by decide +kernel) (by decide +kernel) rfl T1830),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page3
