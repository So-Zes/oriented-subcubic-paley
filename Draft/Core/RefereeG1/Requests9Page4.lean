module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_92
public import Draft.Parts.Tables.GateG1_93

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page4

open GateSheet GateBits

def codes : List Nat := [3484, 7858, 9316, 9964, 1552, 1714, 3658, 8032, 1786, 3730, 8104, 3892, 8266, 1792, 3736, 8110, 3898, 8272, 3970, 8344, 4414, 4630, 5116, 10948, 4648, 5134, 10966, 5350, 11182, 4492, 4654, 5140, 10972, 4708, 5194, 11026, 5356, 11188, 4726, 5212]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 3484) P1831 W1831 B1831
      (by decide +kernel) (by decide +kernel) rfl T1831),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7858) P1832 W1832 B1832
      (by decide +kernel) (by decide +kernel) rfl T1832),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9316) P1833 W1833 B1833
      (by decide +kernel) (by decide +kernel) rfl T1833),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9964) P1834 W1834 B1834
      (by decide +kernel) (by decide +kernel) rfl T1834),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1552) P1835 W1835 B1835
      (by decide +kernel) (by decide +kernel) rfl T1835),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1714) P1836 W1836 B1836
      (by decide +kernel) (by decide +kernel) rfl T1836),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3658) P1837 W1837 B1837
      (by decide +kernel) (by decide +kernel) rfl T1837),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8032) P1838 W1838 B1838
      (by decide +kernel) (by decide +kernel) rfl T1838),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1786) P1839 W1839 B1839
      (by decide +kernel) (by decide +kernel) rfl T1839),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3730) P1840 W1840 B1840
      (by decide +kernel) (by decide +kernel) rfl T1840),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8104) P1841 W1841 B1841
      (by decide +kernel) (by decide +kernel) rfl T1841),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3892) P1842 W1842 B1842
      (by decide +kernel) (by decide +kernel) rfl T1842),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8266) P1843 W1843 B1843
      (by decide +kernel) (by decide +kernel) rfl T1843),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1792) P1844 W1844 B1844
      (by decide +kernel) (by decide +kernel) rfl T1844),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3736) P1845 W1845 B1845
      (by decide +kernel) (by decide +kernel) rfl T1845),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8110) P1846 W1846 B1846
      (by decide +kernel) (by decide +kernel) rfl T1846),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3898) P1847 W1847 B1847
      (by decide +kernel) (by decide +kernel) rfl T1847),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8272) P1848 W1848 B1848
      (by decide +kernel) (by decide +kernel) rfl T1848),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3970) P1849 W1849 B1849
      (by decide +kernel) (by decide +kernel) rfl T1849),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8344) P1850 W1850 B1850
      (by decide +kernel) (by decide +kernel) rfl T1850),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4414) P1851 W1851 B1851
      (by decide +kernel) (by decide +kernel) rfl T1851),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4630) P1852 W1852 B1852
      (by decide +kernel) (by decide +kernel) rfl T1852),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5116) P1853 W1853 B1853
      (by decide +kernel) (by decide +kernel) rfl T1853),
    Or.inl (PublishedFull.of_table (stencil models[9]! 10948) P1854 W1854 B1854
      (by decide +kernel) (by decide +kernel) rfl T1854),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4648) P1855 W1855 B1855
      (by decide +kernel) (by decide +kernel) rfl T1855),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5134) P1856 W1856 B1856
      (by decide +kernel) (by decide +kernel) rfl T1856),
    Or.inl (PublishedFull.of_table (stencil models[9]! 10966) P1857 W1857 B1857
      (by decide +kernel) (by decide +kernel) rfl T1857),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5350) P1858 W1858 B1858
      (by decide +kernel) (by decide +kernel) rfl T1858),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11182) P1859 W1859 B1859
      (by decide +kernel) (by decide +kernel) rfl T1859),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4492) P1860 W1860 B1860
      (by decide +kernel) (by decide +kernel) rfl T1860),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4654) P1861 W1861 B1861
      (by decide +kernel) (by decide +kernel) rfl T1861),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5140) P1862 W1862 B1862
      (by decide +kernel) (by decide +kernel) rfl T1862),
    Or.inl (PublishedFull.of_table (stencil models[9]! 10972) P1863 W1863 B1863
      (by decide +kernel) (by decide +kernel) rfl T1863),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4708) P1864 W1864 B1864
      (by decide +kernel) (by decide +kernel) rfl T1864),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5194) P1865 W1865 B1865
      (by decide +kernel) (by decide +kernel) rfl T1865),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11026) P1866 W1866 B1866
      (by decide +kernel) (by decide +kernel) rfl T1866),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5356) P1867 W1867 B1867
      (by decide +kernel) (by decide +kernel) rfl T1867),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11188) P1868 W1868 B1868
      (by decide +kernel) (by decide +kernel) rfl T1868),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4726) P1869 W1869 B1869
      (by decide +kernel) (by decide +kernel) rfl T1869),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5212) P1870 W1870 B1870
      (by decide +kernel) (by decide +kernel) rfl T1870),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page4
