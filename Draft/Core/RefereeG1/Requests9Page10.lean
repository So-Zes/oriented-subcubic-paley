module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_93
public import Draft.Parts.Tables.GateG1_94

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page10

open GateSheet GateBits

def codes : List Nat := [14587, 17503, 235, 559, 4446, 4447, 13195, 667, 1638, 1639, 13303, 1963, 4879, 5851, 14599, 17515, 4591, 13339, 4915, 13663, 5023, 13771, 5995, 14743, 17659, 6319, 15067, 17983, 224, 548, 4436, 13184, 656, 1628, 13292, 1952, 4868, 5840, 14588, 17504]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 14587) P2071 W2071 B2071
      (by decide +kernel) (by decide +kernel) rfl T2071),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17503) P2072 W2072 B2072
      (by decide +kernel) (by decide +kernel) rfl T2072),
    Or.inl (PublishedFull.of_table (stencil models[9]! 235) P2073 W2073 B2073
      (by decide +kernel) (by decide +kernel) rfl T2073),
    Or.inl (PublishedFull.of_table (stencil models[9]! 559) P2074 W2074 B2074
      (by decide +kernel) (by decide +kernel) rfl T2074),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4446) P2075 W2075 B2075
      (by decide +kernel) (by decide +kernel) rfl T2075),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4447) P2076 W2076 B2076
      (by decide +kernel) (by decide +kernel) rfl T2076),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13195) P2077 W2077 B2077
      (by decide +kernel) (by decide +kernel) rfl T2077),
    Or.inl (PublishedFull.of_table (stencil models[9]! 667) P2078 W2078 B2078
      (by decide +kernel) (by decide +kernel) rfl T2078),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1638) P2079 W2079 B2079
      (by decide +kernel) (by decide +kernel) rfl T2079),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1639) P2080 W2080 B2080
      (by decide +kernel) (by decide +kernel) rfl T2080),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13303) P2081 W2081 B2081
      (by decide +kernel) (by decide +kernel) rfl T2081),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1963) P2082 W2082 B2082
      (by decide +kernel) (by decide +kernel) rfl T2082),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4879) P2083 W2083 B2083
      (by decide +kernel) (by decide +kernel) rfl T2083),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5851) P2084 W2084 B2084
      (by decide +kernel) (by decide +kernel) rfl T2084),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14599) P2085 W2085 B2085
      (by decide +kernel) (by decide +kernel) rfl T2085),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17515) P2086 W2086 B2086
      (by decide +kernel) (by decide +kernel) rfl T2086),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4591) P2087 W2087 B2087
      (by decide +kernel) (by decide +kernel) rfl T2087),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13339) P2088 W2088 B2088
      (by decide +kernel) (by decide +kernel) rfl T2088),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4915) P2089 W2089 B2089
      (by decide +kernel) (by decide +kernel) rfl T2089),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13663) P2090 W2090 B2090
      (by decide +kernel) (by decide +kernel) rfl T2090),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5023) P2091 W2091 B2091
      (by decide +kernel) (by decide +kernel) rfl T2091),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13771) P2092 W2092 B2092
      (by decide +kernel) (by decide +kernel) rfl T2092),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5995) P2093 W2093 B2093
      (by decide +kernel) (by decide +kernel) rfl T2093),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14743) P2094 W2094 B2094
      (by decide +kernel) (by decide +kernel) rfl T2094),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17659) P2095 W2095 B2095
      (by decide +kernel) (by decide +kernel) rfl T2095),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6319) P2096 W2096 B2096
      (by decide +kernel) (by decide +kernel) rfl T2096),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15067) P2097 W2097 B2097
      (by decide +kernel) (by decide +kernel) rfl T2097),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17983) P2098 W2098 B2098
      (by decide +kernel) (by decide +kernel) rfl T2098),
    Or.inl (PublishedFull.of_table (stencil models[9]! 224) P2099 W2099 B2099
      (by decide +kernel) (by decide +kernel) rfl T2099),
    Or.inl (PublishedFull.of_table (stencil models[9]! 548) P2100 W2100 B2100
      (by decide +kernel) (by decide +kernel) rfl T2100),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4436) P2101 W2101 B2101
      (by decide +kernel) (by decide +kernel) rfl T2101),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13184) P2102 W2102 B2102
      (by decide +kernel) (by decide +kernel) rfl T2102),
    Or.inl (PublishedFull.of_table (stencil models[9]! 656) P2103 W2103 B2103
      (by decide +kernel) (by decide +kernel) rfl T2103),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1628) P2104 W2104 B2104
      (by decide +kernel) (by decide +kernel) rfl T2104),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13292) P2105 W2105 B2105
      (by decide +kernel) (by decide +kernel) rfl T2105),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1952) P2106 W2106 B2106
      (by decide +kernel) (by decide +kernel) rfl T2106),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4868) P2107 W2107 B2107
      (by decide +kernel) (by decide +kernel) rfl T2107),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5840) P2108 W2108 B2108
      (by decide +kernel) (by decide +kernel) rfl T2108),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14588) P2109 W2109 B2109
      (by decide +kernel) (by decide +kernel) rfl T2109),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17504) P2110 W2110 B2110
      (by decide +kernel) (by decide +kernel) rfl T2110),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page10
