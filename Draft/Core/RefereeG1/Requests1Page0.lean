module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_06
public import Draft.Parts.Tables.GateG1_07

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests1Page0

open GateSheet GateBits

def codes : List Nat := [121, 337, 823, 355, 841, 361, 847, 363, 849, 113, 119, 353, 839, 41, 122, 338, 824, 356, 842, 1058, 362, 848, 1082, 97, 123, 339, 825, 43, 124, 340, 826, 358, 844, 1060, 366, 852, 1068, 103, 129, 345]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[1]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[1]! 121) P125 W125 B125
      (by decide +kernel) (by decide +kernel) rfl T125),
    Or.inl (PublishedFull.of_table (stencil models[1]! 337) P126 W126 B126
      (by decide +kernel) (by decide +kernel) rfl T126),
    Or.inl (PublishedFull.of_table (stencil models[1]! 823) P127 W127 B127
      (by decide +kernel) (by decide +kernel) rfl T127),
    Or.inl (PublishedFull.of_table (stencil models[1]! 355) P128 W128 B128
      (by decide +kernel) (by decide +kernel) rfl T128),
    Or.inl (PublishedFull.of_table (stencil models[1]! 841) P129 W129 B129
      (by decide +kernel) (by decide +kernel) rfl T129),
    Published.Row.of_plan (stencil models[1]! 361) P130 W130 B130 S130
      (by decide +kernel) (by decide +kernel) T130 plan130 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 847) P131 W131 B131
      (by decide +kernel) (by decide +kernel) rfl T131),
    Published.Row.of_plan (stencil models[1]! 363) P132 W132 B132 S132
      (by decide +kernel) (by decide +kernel) T132 plan132 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 849) P133 W133 B133 S133
      (by decide +kernel) (by decide +kernel) T133 plan133 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 113) P134 W134 B134
      (by decide +kernel) (by decide +kernel) rfl T134),
    Or.inl (PublishedFull.of_table (stencil models[1]! 119) P135 W135 B135
      (by decide +kernel) (by decide +kernel) rfl T135),
    Published.Row.of_plan (stencil models[1]! 353) P136 W136 B136 S136
      (by decide +kernel) (by decide +kernel) T136 plan136 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 839) P137 W137 B137 S137
      (by decide +kernel) (by decide +kernel) T137 plan137 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 41) P138 W138 B138
      (by decide +kernel) (by decide +kernel) rfl T138),
    Or.inl (PublishedFull.of_table (stencil models[1]! 122) P139 W139 B139
      (by decide +kernel) (by decide +kernel) rfl T139),
    Or.inl (PublishedFull.of_table (stencil models[1]! 338) P140 W140 B140
      (by decide +kernel) (by decide +kernel) rfl T140),
    Or.inl (PublishedFull.of_table (stencil models[1]! 824) P141 W141 B141
      (by decide +kernel) (by decide +kernel) rfl T141),
    Published.Row.of_plan (stencil models[1]! 356) P142 W142 B142 S142
      (by decide +kernel) (by decide +kernel) T142 plan142 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 842) P143 W143 B143 S143
      (by decide +kernel) (by decide +kernel) T143 plan143 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1058) P144 W144 B144 S144
      (by decide +kernel) (by decide +kernel) T144 plan144 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 362) P145 W145 B145 S145
      (by decide +kernel) (by decide +kernel) T145 plan145 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 848) P146 W146 B146 S146
      (by decide +kernel) (by decide +kernel) T146 plan146 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1082) P147 W147 B147 S147
      (by decide +kernel) (by decide +kernel) T147 plan147 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 97) P148 W148 B148
      (by decide +kernel) (by decide +kernel) rfl T148),
    Or.inl (PublishedFull.of_table (stencil models[1]! 123) P149 W149 B149
      (by decide +kernel) (by decide +kernel) rfl T149),
    Published.Row.of_plan (stencil models[1]! 339) P150 W150 B150 S150
      (by decide +kernel) (by decide +kernel) T150 plan150 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 825) P151 W151 B151
      (by decide +kernel) (by decide +kernel) rfl T151),
    Or.inl (PublishedFull.of_table (stencil models[1]! 43) P152 W152 B152
      (by decide +kernel) (by decide +kernel) rfl T152),
    Or.inl (PublishedFull.of_table (stencil models[1]! 124) P153 W153 B153
      (by decide +kernel) (by decide +kernel) rfl T153),
    Published.Row.of_plan (stencil models[1]! 340) P154 W154 B154 S154
      (by decide +kernel) (by decide +kernel) T154 plan154 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 826) P155 W155 B155
      (by decide +kernel) (by decide +kernel) rfl T155),
    Or.inl (PublishedFull.of_table (stencil models[1]! 358) P156 W156 B156
      (by decide +kernel) (by decide +kernel) rfl T156),
    Published.Row.of_plan (stencil models[1]! 844) P157 W157 B157 S157
      (by decide +kernel) (by decide +kernel) T157 plan157 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1060) P158 W158 B158 S158
      (by decide +kernel) (by decide +kernel) T158 plan158 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 366) P159 W159 B159 S159
      (by decide +kernel) (by decide +kernel) T159 plan159 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 852) P160 W160 B160 S160
      (by decide +kernel) (by decide +kernel) T160 plan160 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1068) P161 W161 B161 S161
      (by decide +kernel) (by decide +kernel) T161 plan161 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 103) P162 W162 B162
      (by decide +kernel) (by decide +kernel) rfl T162),
    Or.inl (PublishedFull.of_table (stencil models[1]! 129) P163 W163 B163
      (by decide +kernel) (by decide +kernel) rfl T163),
    Or.inl (PublishedFull.of_table (stencil models[1]! 345) P164 W164 B164
      (by decide +kernel) (by decide +kernel) rfl T164),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests1Page0
