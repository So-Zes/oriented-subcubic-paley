module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_03
public import Draft.Parts.Tables.GateG1_04
public import Draft.Parts.Tables.GateG1_06

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests0Page2

open GateSheet GateBits

def codes : List Nat := [535, 613, 463, 469, 550, 652, 679, 685, 296, 305, 197, 413, 440, 521, 317, 209, 425, 452, 533, 677, 79, 321, 322, 187, 213, 429, 214, 430, 456, 457, 511, 537, 538, 223, 465, 466, 655, 681, 682, 235]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[0]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[0]! 535) P80 W80 B80
      (by decide +kernel) (by decide +kernel) rfl T80),
    Or.inl (PublishedFull.of_table (stencil models[0]! 613) P81 W81 B81
      (by decide +kernel) (by decide +kernel) rfl T81),
    Or.inl (PublishedFull.of_table (stencil models[0]! 463) P82 W82 B82
      (by decide +kernel) (by decide +kernel) rfl T82),
    Or.inl (PublishedFull.of_table (stencil models[0]! 469) P83 W83 B83
      (by decide +kernel) (by decide +kernel) rfl T83),
    Or.inl (PublishedFull.of_table (stencil models[0]! 550) P84 W84 B84
      (by decide +kernel) (by decide +kernel) rfl T84),
    Or.inl (PublishedFull.of_table (stencil models[0]! 652) P85 W85 B85
      (by decide +kernel) (by decide +kernel) rfl T85),
    Or.inl (PublishedFull.of_table (stencil models[0]! 679) P86 W86 B86
      (by decide +kernel) (by decide +kernel) rfl T86),
    Or.inl (PublishedFull.of_table (stencil models[0]! 685) P87 W87 B87
      (by decide +kernel) (by decide +kernel) rfl T87),
    Or.inl (PublishedFull.of_table (stencil models[0]! 296) P88 W88 B88
      (by decide +kernel) (by decide +kernel) rfl T88),
    Or.inl (PublishedFull.of_table (stencil models[0]! 305) P89 W89 B89
      (by decide +kernel) (by decide +kernel) rfl T89),
    Or.inl (PublishedFull.of_table (stencil models[0]! 197) P90 W90 B90
      (by decide +kernel) (by decide +kernel) rfl T90),
    Or.inl (PublishedFull.of_table (stencil models[0]! 413) P91 W91 B91
      (by decide +kernel) (by decide +kernel) rfl T91),
    Or.inl (PublishedFull.of_table (stencil models[0]! 440) P92 W92 B92
      (by decide +kernel) (by decide +kernel) rfl T92),
    Or.inl (PublishedFull.of_table (stencil models[0]! 521) P93 W93 B93
      (by decide +kernel) (by decide +kernel) rfl T93),
    Or.inl (PublishedFull.of_table (stencil models[0]! 317) P94 W94 B94
      (by decide +kernel) (by decide +kernel) rfl T94),
    Or.inl (PublishedFull.of_table (stencil models[0]! 209) P95 W95 B95
      (by decide +kernel) (by decide +kernel) rfl T95),
    Or.inl (PublishedFull.of_table (stencil models[0]! 425) P96 W96 B96
      (by decide +kernel) (by decide +kernel) rfl T96),
    Or.inl (PublishedFull.of_table (stencil models[0]! 452) P97 W97 B97
      (by decide +kernel) (by decide +kernel) rfl T97),
    Or.inl (PublishedFull.of_table (stencil models[0]! 533) P98 W98 B98
      (by decide +kernel) (by decide +kernel) rfl T98),
    Or.inl (PublishedFull.of_table (stencil models[0]! 677) P99 W99 B99
      (by decide +kernel) (by decide +kernel) rfl T99),
    Or.inl (PublishedFull.of_table (stencil models[0]! 79) P100 W100 B100
      (by decide +kernel) (by decide +kernel) rfl T100),
    Or.inl (PublishedFull.of_table (stencil models[0]! 321) P101 W101 B101
      (by decide +kernel) (by decide +kernel) rfl T101),
    Or.inl (PublishedFull.of_table (stencil models[0]! 322) P102 W102 B102
      (by decide +kernel) (by decide +kernel) rfl T102),
    Or.inl (PublishedFull.of_table (stencil models[0]! 187) P103 W103 B103
      (by decide +kernel) (by decide +kernel) rfl T103),
    Or.inl (PublishedFull.of_table (stencil models[0]! 213) P104 W104 B104
      (by decide +kernel) (by decide +kernel) rfl T104),
    Or.inl (PublishedFull.of_table (stencil models[0]! 429) P105 W105 B105
      (by decide +kernel) (by decide +kernel) rfl T105),
    Or.inl (PublishedFull.of_table (stencil models[0]! 214) P106 W106 B106
      (by decide +kernel) (by decide +kernel) rfl T106),
    Or.inl (PublishedFull.of_table (stencil models[0]! 430) P107 W107 B107
      (by decide +kernel) (by decide +kernel) rfl T107),
    Or.inl (PublishedFull.of_table (stencil models[0]! 456) P108 W108 B108
      (by decide +kernel) (by decide +kernel) rfl T108),
    Published.Row.of_plan (stencil models[0]! 457) P109 W109 B109 S109
      (by decide +kernel) (by decide +kernel) T109 plan109 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 511) P110 W110 B110
      (by decide +kernel) (by decide +kernel) rfl T110),
    Or.inl (PublishedFull.of_table (stencil models[0]! 537) P111 W111 B111
      (by decide +kernel) (by decide +kernel) rfl T111),
    Or.inl (PublishedFull.of_table (stencil models[0]! 538) P112 W112 B112
      (by decide +kernel) (by decide +kernel) rfl T112),
    Or.inl (PublishedFull.of_table (stencil models[0]! 223) P113 W113 B113
      (by decide +kernel) (by decide +kernel) rfl T113),
    Or.inl (PublishedFull.of_table (stencil models[0]! 465) P114 W114 B114
      (by decide +kernel) (by decide +kernel) rfl T114),
    Or.inl (PublishedFull.of_table (stencil models[0]! 466) P115 W115 B115
      (by decide +kernel) (by decide +kernel) rfl T115),
    Or.inl (PublishedFull.of_table (stencil models[0]! 655) P116 W116 B116
      (by decide +kernel) (by decide +kernel) rfl T116),
    Or.inl (PublishedFull.of_table (stencil models[0]! 681) P117 W117 B117
      (by decide +kernel) (by decide +kernel) rfl T117),
    Or.inl (PublishedFull.of_table (stencil models[0]! 682) P118 W118 B118
      (by decide +kernel) (by decide +kernel) rfl T118),
    Or.inl (PublishedFull.of_table (stencil models[0]! 235) P119 W119 B119
      (by decide +kernel) (by decide +kernel) rfl T119),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests0Page2
