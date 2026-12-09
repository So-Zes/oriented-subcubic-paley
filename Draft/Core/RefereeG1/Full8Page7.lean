module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_49
public import Draft.Parts.Tables.GateG1_50

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page7

open GateSheet GateBits

def codes : List Nat := [8939, 3323, 7697, 9155, 9641, 385, 2329, 6702, 6703, 205, 421, 907, 6739, 439, 925, 6757, 1141, 6973, 7459, 1302, 1788, 13236, 157, 397, 883, 2340, 2341, 6715, 910, 211, 427, 912, 913, 6745, 451, 936, 937, 2395, 6769, 1152, 1153, 2611, 6985, 3096]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 8939) P1121 W1121 B1121
      (by decide +kernel) (by decide +kernel) rfl T1121,
    PublishedFull.of_table (stencil models[8]! 3323) P1122 W1122 B1122
      (by decide +kernel) (by decide +kernel) rfl T1122,
    PublishedFull.of_table (stencil models[8]! 7697) P1123 W1123 B1123
      (by decide +kernel) (by decide +kernel) rfl T1123,
    PublishedFull.of_table (stencil models[8]! 9155) P1124 W1124 B1124
      (by decide +kernel) (by decide +kernel) rfl T1124,
    PublishedFull.of_table (stencil models[8]! 9641) P1125 W1125 B1125
      (by decide +kernel) (by decide +kernel) rfl T1125,
    PublishedFull.of_table (stencil models[8]! 385) P1126 W1126 B1126
      (by decide +kernel) (by decide +kernel) rfl T1126,
    PublishedFull.of_table (stencil models[8]! 2329) P1127 W1127 B1127
      (by decide +kernel) (by decide +kernel) rfl T1127,
    PublishedFull.of_table (stencil models[8]! 6702) P1128 W1128 B1128
      (by decide +kernel) (by decide +kernel) rfl T1128,
    PublishedFull.of_table (stencil models[8]! 6703) P1129 W1129 B1129
      (by decide +kernel) (by decide +kernel) rfl T1129,
    PublishedFull.of_table (stencil models[8]! 205) P1130 W1130 B1130
      (by decide +kernel) (by decide +kernel) rfl T1130,
    PublishedFull.of_table (stencil models[8]! 421) P1131 W1131 B1131
      (by decide +kernel) (by decide +kernel) rfl T1131,
    PublishedFull.of_table (stencil models[8]! 907) P1132 W1132 B1132
      (by decide +kernel) (by decide +kernel) rfl T1132,
    PublishedFull.of_table (stencil models[8]! 6739) P1133 W1133 B1133
      (by decide +kernel) (by decide +kernel) rfl T1133,
    PublishedFull.of_table (stencil models[8]! 439) P1134 W1134 B1134
      (by decide +kernel) (by decide +kernel) rfl T1134,
    PublishedFull.of_table (stencil models[8]! 925) P1135 W1135 B1135
      (by decide +kernel) (by decide +kernel) rfl T1135,
    PublishedFull.of_table (stencil models[8]! 6757) P1136 W1136 B1136
      (by decide +kernel) (by decide +kernel) rfl T1136,
    PublishedFull.of_table (stencil models[8]! 1141) P1137 W1137 B1137
      (by decide +kernel) (by decide +kernel) rfl T1137,
    PublishedFull.of_table (stencil models[8]! 6973) P1138 W1138 B1138
      (by decide +kernel) (by decide +kernel) rfl T1138,
    PublishedFull.of_table (stencil models[8]! 7459) P1139 W1139 B1139
      (by decide +kernel) (by decide +kernel) rfl T1139,
    PublishedFull.of_table (stencil models[8]! 1302) P1140 W1140 B1140
      (by decide +kernel) (by decide +kernel) rfl T1140,
    PublishedFull.of_table (stencil models[8]! 1788) P1141 W1141 B1141
      (by decide +kernel) (by decide +kernel) rfl T1141,
    PublishedFull.of_table (stencil models[8]! 13236) P1142 W1142 B1142
      (by decide +kernel) (by decide +kernel) rfl T1142,
    PublishedFull.of_table (stencil models[8]! 157) P1143 W1143 B1143
      (by decide +kernel) (by decide +kernel) rfl T1143,
    PublishedFull.of_table (stencil models[8]! 397) P1144 W1144 B1144
      (by decide +kernel) (by decide +kernel) rfl T1144,
    PublishedFull.of_table (stencil models[8]! 883) P1145 W1145 B1145
      (by decide +kernel) (by decide +kernel) rfl T1145,
    PublishedFull.of_table (stencil models[8]! 2340) P1146 W1146 B1146
      (by decide +kernel) (by decide +kernel) rfl T1146,
    PublishedFull.of_table (stencil models[8]! 2341) P1147 W1147 B1147
      (by decide +kernel) (by decide +kernel) rfl T1147,
    PublishedFull.of_table (stencil models[8]! 6715) P1148 W1148 B1148
      (by decide +kernel) (by decide +kernel) rfl T1148,
    PublishedFull.of_table (stencil models[8]! 910) P1149 W1149 B1149
      (by decide +kernel) (by decide +kernel) rfl T1149,
    PublishedFull.of_table (stencil models[8]! 211) P1150 W1150 B1150
      (by decide +kernel) (by decide +kernel) rfl T1150,
    PublishedFull.of_table (stencil models[8]! 427) P1151 W1151 B1151
      (by decide +kernel) (by decide +kernel) rfl T1151,
    PublishedFull.of_table (stencil models[8]! 912) P1152 W1152 B1152
      (by decide +kernel) (by decide +kernel) rfl T1152,
    PublishedFull.of_table (stencil models[8]! 913) P1153 W1153 B1153
      (by decide +kernel) (by decide +kernel) rfl T1153,
    PublishedFull.of_table (stencil models[8]! 6745) P1154 W1154 B1154
      (by decide +kernel) (by decide +kernel) rfl T1154,
    PublishedFull.of_table (stencil models[8]! 451) P1155 W1155 B1155
      (by decide +kernel) (by decide +kernel) rfl T1155,
    PublishedFull.of_table (stencil models[8]! 936) P1156 W1156 B1156
      (by decide +kernel) (by decide +kernel) rfl T1156,
    PublishedFull.of_table (stencil models[8]! 937) P1157 W1157 B1157
      (by decide +kernel) (by decide +kernel) rfl T1157,
    PublishedFull.of_table (stencil models[8]! 2395) P1158 W1158 B1158
      (by decide +kernel) (by decide +kernel) rfl T1158,
    PublishedFull.of_table (stencil models[8]! 6769) P1159 W1159 B1159
      (by decide +kernel) (by decide +kernel) rfl T1159,
    PublishedFull.of_table (stencil models[8]! 1152) P1160 W1160 B1160
      (by decide +kernel) (by decide +kernel) rfl T1160,
    PublishedFull.of_table (stencil models[8]! 1153) P1161 W1161 B1161
      (by decide +kernel) (by decide +kernel) rfl T1161,
    PublishedFull.of_table (stencil models[8]! 2611) P1162 W1162 B1162
      (by decide +kernel) (by decide +kernel) rfl T1162,
    PublishedFull.of_table (stencil models[8]! 6985) P1163 W1163 B1163
      (by decide +kernel) (by decide +kernel) rfl T1163,
    PublishedFull.of_table (stencil models[8]! 3096) P1164 W1164 B1164
      (by decide +kernel) (by decide +kernel) rfl T1164,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page7
