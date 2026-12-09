module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_94

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page11

open GateSheet GateBits

def codes : List Nat := [236, 560, 4448, 13196, 668, 1640, 13304, 1964, 4880, 5852, 14600, 17516, 4592, 13340, 4916, 13664, 5024, 13772, 5996, 14744, 17660, 6320, 15068, 17984]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 236) P2111 W2111 B2111
      (by decide +kernel) (by decide +kernel) rfl T2111),
    Or.inl (PublishedFull.of_table (stencil models[9]! 560) P2112 W2112 B2112
      (by decide +kernel) (by decide +kernel) rfl T2112),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4448) P2113 W2113 B2113
      (by decide +kernel) (by decide +kernel) rfl T2113),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13196) P2114 W2114 B2114
      (by decide +kernel) (by decide +kernel) rfl T2114),
    Or.inl (PublishedFull.of_table (stencil models[9]! 668) P2115 W2115 B2115
      (by decide +kernel) (by decide +kernel) rfl T2115),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1640) P2116 W2116 B2116
      (by decide +kernel) (by decide +kernel) rfl T2116),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13304) P2117 W2117 B2117
      (by decide +kernel) (by decide +kernel) rfl T2117),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1964) P2118 W2118 B2118
      (by decide +kernel) (by decide +kernel) rfl T2118),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4880) P2119 W2119 B2119
      (by decide +kernel) (by decide +kernel) rfl T2119),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5852) P2120 W2120 B2120
      (by decide +kernel) (by decide +kernel) rfl T2120),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14600) P2121 W2121 B2121
      (by decide +kernel) (by decide +kernel) rfl T2121),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17516) P2122 W2122 B2122
      (by decide +kernel) (by decide +kernel) rfl T2122),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4592) P2123 W2123 B2123
      (by decide +kernel) (by decide +kernel) rfl T2123),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13340) P2124 W2124 B2124
      (by decide +kernel) (by decide +kernel) rfl T2124),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4916) P2125 W2125 B2125
      (by decide +kernel) (by decide +kernel) rfl T2125),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13664) P2126 W2126 B2126
      (by decide +kernel) (by decide +kernel) rfl T2126),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5024) P2127 W2127 B2127
      (by decide +kernel) (by decide +kernel) rfl T2127),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13772) P2128 W2128 B2128
      (by decide +kernel) (by decide +kernel) rfl T2128),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5996) P2129 W2129 B2129
      (by decide +kernel) (by decide +kernel) rfl T2129),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14744) P2130 W2130 B2130
      (by decide +kernel) (by decide +kernel) rfl T2130),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17660) P2131 W2131 B2131
      (by decide +kernel) (by decide +kernel) rfl T2131),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6320) P2132 W2132 B2132
      (by decide +kernel) (by decide +kernel) rfl T2132),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15068) P2133 W2133 B2133
      (by decide +kernel) (by decide +kernel) rfl T2133),
    Or.inl (PublishedFull.of_table (stencil models[9]! 17984) P2134 W2134 B2134
      (by decide +kernel) (by decide +kernel) rfl T2134),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page11
