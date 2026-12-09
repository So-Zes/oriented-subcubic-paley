module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_93

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page5

open GateSheet GateBits

def codes : List Nat := [11044, 5374, 11206, 5428, 11260, 13162, 13216, 13864, 15322, 13234, 13396, 13882, 15340, 13450, 13936, 15394, 14098, 15556, 13240, 13888, 15346, 13942, 15400, 13474, 13960, 15418, 14122, 15580, 14176, 15634, 6728, 6734, 6752, 6968, 7454, 8912, 2678, 2684, 2702, 2756]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 11044) P1871 W1871 B1871
      (by decide +kernel) (by decide +kernel) rfl T1871),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5374) P1872 W1872 B1872
      (by decide +kernel) (by decide +kernel) rfl T1872),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11206) P1873 W1873 B1873
      (by decide +kernel) (by decide +kernel) rfl T1873),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5428) P1874 W1874 B1874
      (by decide +kernel) (by decide +kernel) rfl T1874),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11260) P1875 W1875 B1875
      (by decide +kernel) (by decide +kernel) rfl T1875),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13162) P1876 W1876 B1876
      (by decide +kernel) (by decide +kernel) rfl T1876),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13216) P1877 W1877 B1877
      (by decide +kernel) (by decide +kernel) rfl T1877),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13864) P1878 W1878 B1878
      (by decide +kernel) (by decide +kernel) rfl T1878),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15322) P1879 W1879 B1879
      (by decide +kernel) (by decide +kernel) rfl T1879),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13234) P1880 W1880 B1880
      (by decide +kernel) (by decide +kernel) rfl T1880),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13396) P1881 W1881 B1881
      (by decide +kernel) (by decide +kernel) rfl T1881),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13882) P1882 W1882 B1882
      (by decide +kernel) (by decide +kernel) rfl T1882),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15340) P1883 W1883 B1883
      (by decide +kernel) (by decide +kernel) rfl T1883),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13450) P1884 W1884 B1884
      (by decide +kernel) (by decide +kernel) rfl T1884),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13936) P1885 W1885 B1885
      (by decide +kernel) (by decide +kernel) rfl T1885),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15394) P1886 W1886 B1886
      (by decide +kernel) (by decide +kernel) rfl T1886),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14098) P1887 W1887 B1887
      (by decide +kernel) (by decide +kernel) rfl T1887),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15556) P1888 W1888 B1888
      (by decide +kernel) (by decide +kernel) rfl T1888),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13240) P1889 W1889 B1889
      (by decide +kernel) (by decide +kernel) rfl T1889),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13888) P1890 W1890 B1890
      (by decide +kernel) (by decide +kernel) rfl T1890),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15346) P1891 W1891 B1891
      (by decide +kernel) (by decide +kernel) rfl T1891),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13942) P1892 W1892 B1892
      (by decide +kernel) (by decide +kernel) rfl T1892),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15400) P1893 W1893 B1893
      (by decide +kernel) (by decide +kernel) rfl T1893),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13474) P1894 W1894 B1894
      (by decide +kernel) (by decide +kernel) rfl T1894),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13960) P1895 W1895 B1895
      (by decide +kernel) (by decide +kernel) rfl T1895),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15418) P1896 W1896 B1896
      (by decide +kernel) (by decide +kernel) rfl T1896),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14122) P1897 W1897 B1897
      (by decide +kernel) (by decide +kernel) rfl T1897),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15580) P1898 W1898 B1898
      (by decide +kernel) (by decide +kernel) rfl T1898),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14176) P1899 W1899 B1899
      (by decide +kernel) (by decide +kernel) rfl T1899),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15634) P1900 W1900 B1900
      (by decide +kernel) (by decide +kernel) rfl T1900),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6728) P1901 W1901 B1901
      (by decide +kernel) (by decide +kernel) rfl T1901),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6734) P1902 W1902 B1902
      (by decide +kernel) (by decide +kernel) rfl T1902),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6752) P1903 W1903 B1903
      (by decide +kernel) (by decide +kernel) rfl T1903),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6968) P1904 W1904 B1904
      (by decide +kernel) (by decide +kernel) rfl T1904),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7454) P1905 W1905 B1905
      (by decide +kernel) (by decide +kernel) rfl T1905),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8912) P1906 W1906 B1906
      (by decide +kernel) (by decide +kernel) rfl T1906),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2678) P1907 W1907 B1907
      (by decide +kernel) (by decide +kernel) rfl T1907),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2684) P1908 W1908 B1908
      (by decide +kernel) (by decide +kernel) rfl T1908),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2702) P1909 W1909 B1909
      (by decide +kernel) (by decide +kernel) rfl T1909),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2756) P1910 W1910 B1910
      (by decide +kernel) (by decide +kernel) rfl T1910),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page5
