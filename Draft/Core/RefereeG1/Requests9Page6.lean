module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_93

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page6

open GateSheet GateBits

def codes : List Nat := [3404, 9236, 4622, 4628, 4646, 4700, 5348, 11180, 13208, 13214, 13232, 13448, 13934, 15392, 6622, 1222, 1708, 13156, 2260, 910, 1558, 4420, 4438, 13180, 1630, 13288, 13294, 13312, 13528, 14014, 15472, 1948, 4864, 4870, 4888, 4942, 5590, 11422, 143, 305]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 3404) P1911 W1911 B1911
      (by decide +kernel) (by decide +kernel) rfl T1911),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9236) P1912 W1912 B1912
      (by decide +kernel) (by decide +kernel) rfl T1912),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4622) P1913 W1913 B1913
      (by decide +kernel) (by decide +kernel) rfl T1913),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4628) P1914 W1914 B1914
      (by decide +kernel) (by decide +kernel) rfl T1914),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4646) P1915 W1915 B1915
      (by decide +kernel) (by decide +kernel) rfl T1915),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4700) P1916 W1916 B1916
      (by decide +kernel) (by decide +kernel) rfl T1916),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5348) P1917 W1917 B1917
      (by decide +kernel) (by decide +kernel) rfl T1917),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11180) P1918 W1918 B1918
      (by decide +kernel) (by decide +kernel) rfl T1918),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13208) P1919 W1919 B1919
      (by decide +kernel) (by decide +kernel) rfl T1919),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13214) P1920 W1920 B1920
      (by decide +kernel) (by decide +kernel) rfl T1920),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13232) P1921 W1921 B1921
      (by decide +kernel) (by decide +kernel) rfl T1921),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13448) P1922 W1922 B1922
      (by decide +kernel) (by decide +kernel) rfl T1922),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13934) P1923 W1923 B1923
      (by decide +kernel) (by decide +kernel) rfl T1923),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15392) P1924 W1924 B1924
      (by decide +kernel) (by decide +kernel) rfl T1924),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6622) P1925 W1925 B1925
      (by decide +kernel) (by decide +kernel) rfl T1925),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1222) P1926 W1926 B1926
      (by decide +kernel) (by decide +kernel) rfl T1926),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1708) P1927 W1927 B1927
      (by decide +kernel) (by decide +kernel) rfl T1927),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13156) P1928 W1928 B1928
      (by decide +kernel) (by decide +kernel) rfl T1928),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2260) P1929 W1929 B1929
      (by decide +kernel) (by decide +kernel) rfl T1929),
    Or.inl (PublishedFull.of_table (stencil models[9]! 910) P1930 W1930 B1930
      (by decide +kernel) (by decide +kernel) rfl T1930),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1558) P1931 W1931 B1931
      (by decide +kernel) (by decide +kernel) rfl T1931),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4420) P1932 W1932 B1932
      (by decide +kernel) (by decide +kernel) rfl T1932),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4438) P1933 W1933 B1933
      (by decide +kernel) (by decide +kernel) rfl T1933),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13180) P1934 W1934 B1934
      (by decide +kernel) (by decide +kernel) rfl T1934),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1630) P1935 W1935 B1935
      (by decide +kernel) (by decide +kernel) rfl T1935),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13288) P1936 W1936 B1936
      (by decide +kernel) (by decide +kernel) rfl T1936),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13294) P1937 W1937 B1937
      (by decide +kernel) (by decide +kernel) rfl T1937),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13312) P1938 W1938 B1938
      (by decide +kernel) (by decide +kernel) rfl T1938),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13528) P1939 W1939 B1939
      (by decide +kernel) (by decide +kernel) rfl T1939),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14014) P1940 W1940 B1940
      (by decide +kernel) (by decide +kernel) rfl T1940),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15472) P1941 W1941 B1941
      (by decide +kernel) (by decide +kernel) rfl T1941),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1948) P1942 W1942 B1942
      (by decide +kernel) (by decide +kernel) rfl T1942),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4864) P1943 W1943 B1943
      (by decide +kernel) (by decide +kernel) rfl T1943),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4870) P1944 W1944 B1944
      (by decide +kernel) (by decide +kernel) rfl T1944),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4888) P1945 W1945 B1945
      (by decide +kernel) (by decide +kernel) rfl T1945),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4942) P1946 W1946 B1946
      (by decide +kernel) (by decide +kernel) rfl T1946),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5590) P1947 W1947 B1947
      (by decide +kernel) (by decide +kernel) rfl T1947),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11422) P1948 W1948 B1948
      (by decide +kernel) (by decide +kernel) rfl T1948),
    Or.inl (PublishedFull.of_table (stencil models[9]! 143) P1949 W1949 B1949
      (by decide +kernel) (by decide +kernel) rfl T1949),
    Or.inl (PublishedFull.of_table (stencil models[9]! 305) P1950 W1950 B1950
      (by decide +kernel) (by decide +kernel) rfl T1950),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page6
