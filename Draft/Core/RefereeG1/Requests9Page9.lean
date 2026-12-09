module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_93

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page9

open GateSheet GateBits

def codes : List Nat := [15473, 1949, 1955, 4133, 8507, 4862, 4865, 4871, 4889, 4943, 5591, 11423, 13637, 13691, 14339, 15797, 5837, 5843, 5915, 6077, 14585, 14591, 14663, 14825, 17501, 17507, 17579, 17741, 223, 547, 4435, 13182, 13183, 655, 1627, 13291, 1950, 1951, 4867, 5839]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 15473) P2031 W2031 B2031
      (by decide +kernel) (by decide +kernel) rfl T2031),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1949) P2032 W2032 B2032
      (by decide +kernel) (by decide +kernel) rfl T2032),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1955) P2033 W2033 B2033
      (by decide +kernel) (by decide +kernel) rfl T2033),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4133) P2034 W2034 B2034
      (by decide +kernel) (by decide +kernel) rfl T2034),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8507) P2035 W2035 B2035
      (by decide +kernel) (by decide +kernel) rfl T2035),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4862) P2036 W2036 B2036
      (by decide +kernel) (by decide +kernel) rfl T2036),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4865) P2037 W2037 B2037
      (by decide +kernel) (by decide +kernel) rfl T2037),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4871) P2038 W2038 B2038
      (by decide +kernel) (by decide +kernel) rfl T2038),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4889) P2039 W2039 B2039
      (by decide +kernel) (by decide +kernel) rfl T2039),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4943) P2040 W2040 B2040
      (by decide +kernel) (by decide +kernel) rfl T2040),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5591) P2041 W2041 B2041
      (by decide +kernel) (by decide +kernel) rfl T2041),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11423) P2042 W2042 B2042
      (by decide +kernel) (by decide +kernel) rfl T2042),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13637) P2043 W2043 B2043
      (by decide +kernel) (by decide +kernel) rfl T2043),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13691) P2044 W2044 B2044
      (by decide +kernel) (by decide +kernel) rfl T2044),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14339) P2045 W2045 B2045
      (by decide +kernel) (by decide +kernel) rfl T2045),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15797) P2046 W2046 B2046
      (by decide +kernel) (by decide +kernel) rfl T2046),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5837) P2047 W2047 B2047
      (by decide +kernel) (by decide +kernel) rfl T2047),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5843) P2048 W2048 B2048
      (by decide +kernel) (by decide +kernel) rfl T2048),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5915) P2049 W2049 B2049
      (by decide +kernel) (by decide +kernel) rfl T2049),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6077) P2050 W2050 B2050
      (by decide +kernel) (by decide +kernel) rfl T2050),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14585) P2051 W2051 B2051
      (by decide +kernel) (by decide +kernel) rfl T2051),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14591) P2052 W2052 B2052
      (by decide +kernel) (by decide +kernel) rfl T2052),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14663) P2053 W2053 B2053
      (by decide +kernel) (by decide +kernel) rfl T2053),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14825) P2054 W2054 B2054
      (by decide +kernel) (by decide +kernel) rfl T2054),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17501) P2055 W2055 B2055
      (by decide +kernel) (by decide +kernel) rfl T2055),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17507) P2056 W2056 B2056
      (by decide +kernel) (by decide +kernel) rfl T2056),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17579) P2057 W2057 B2057
      (by decide +kernel) (by decide +kernel) rfl T2057),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17741) P2058 W2058 B2058
      (by decide +kernel) (by decide +kernel) rfl T2058),
    Or.inl (PublishedFull.of_table (stencil models[9]! 223) P2059 W2059 B2059
      (by decide +kernel) (by decide +kernel) rfl T2059),
    Or.inl (PublishedFull.of_table (stencil models[9]! 547) P2060 W2060 B2060
      (by decide +kernel) (by decide +kernel) rfl T2060),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4435) P2061 W2061 B2061
      (by decide +kernel) (by decide +kernel) rfl T2061),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13182) P2062 W2062 B2062
      (by decide +kernel) (by decide +kernel) rfl T2062),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13183) P2063 W2063 B2063
      (by decide +kernel) (by decide +kernel) rfl T2063),
    Or.inl (PublishedFull.of_table (stencil models[9]! 655) P2064 W2064 B2064
      (by decide +kernel) (by decide +kernel) rfl T2064),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1627) P2065 W2065 B2065
      (by decide +kernel) (by decide +kernel) rfl T2065),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13291) P2066 W2066 B2066
      (by decide +kernel) (by decide +kernel) rfl T2066),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1950) P2067 W2067 B2067
      (by decide +kernel) (by decide +kernel) rfl T2067),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1951) P2068 W2068 B2068
      (by decide +kernel) (by decide +kernel) rfl T2068),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4867) P2069 W2069 B2069
      (by decide +kernel) (by decide +kernel) rfl T2069),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5839) P2070 W2070 B2070
      (by decide +kernel) (by decide +kernel) rfl T2070),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page9
