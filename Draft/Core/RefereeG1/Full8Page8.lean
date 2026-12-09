module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_50

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page8

open GateSheet GateBits

def codes : List Nat := [3097, 7470, 7471, 8929, 613, 2773, 1560, 1584, 1585, 1800, 3744, 8118, 4500, 4501, 13249, 229, 949, 2407, 6781, 955, 2413, 6787, 3133, 7507, 8965, 4513, 4518, 4519, 4753, 5239, 11071, 13260, 13261, 13267, 13501, 13987, 15445, 661, 1381, 2839, 7213, 1387, 2845, 7219]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 3097) P1165 W1165 B1165
      (by decide +kernel) (by decide +kernel) rfl T1165,
    PublishedFull.of_table (stencil models[8]! 7470) P1166 W1166 B1166
      (by decide +kernel) (by decide +kernel) rfl T1166,
    PublishedFull.of_table (stencil models[8]! 7471) P1167 W1167 B1167
      (by decide +kernel) (by decide +kernel) rfl T1167,
    PublishedFull.of_table (stencil models[8]! 8929) P1168 W1168 B1168
      (by decide +kernel) (by decide +kernel) rfl T1168,
    PublishedFull.of_table (stencil models[8]! 613) P1169 W1169 B1169
      (by decide +kernel) (by decide +kernel) rfl T1169,
    PublishedFull.of_table (stencil models[8]! 2773) P1170 W1170 B1170
      (by decide +kernel) (by decide +kernel) rfl T1170,
    PublishedFull.of_table (stencil models[8]! 1560) P1171 W1171 B1171
      (by decide +kernel) (by decide +kernel) rfl T1171,
    PublishedFull.of_table (stencil models[8]! 1584) P1172 W1172 B1172
      (by decide +kernel) (by decide +kernel) rfl T1172,
    PublishedFull.of_table (stencil models[8]! 1585) P1173 W1173 B1173
      (by decide +kernel) (by decide +kernel) rfl T1173,
    PublishedFull.of_table (stencil models[8]! 1800) P1174 W1174 B1174
      (by decide +kernel) (by decide +kernel) rfl T1174,
    PublishedFull.of_table (stencil models[8]! 3744) P1175 W1175 B1175
      (by decide +kernel) (by decide +kernel) rfl T1175,
    PublishedFull.of_table (stencil models[8]! 8118) P1176 W1176 B1176
      (by decide +kernel) (by decide +kernel) rfl T1176,
    PublishedFull.of_table (stencil models[8]! 4500) P1177 W1177 B1177
      (by decide +kernel) (by decide +kernel) rfl T1177,
    PublishedFull.of_table (stencil models[8]! 4501) P1178 W1178 B1178
      (by decide +kernel) (by decide +kernel) rfl T1178,
    PublishedFull.of_table (stencil models[8]! 13249) P1179 W1179 B1179
      (by decide +kernel) (by decide +kernel) rfl T1179,
    PublishedFull.of_table (stencil models[8]! 229) P1180 W1180 B1180
      (by decide +kernel) (by decide +kernel) rfl T1180,
    PublishedFull.of_table (stencil models[8]! 949) P1181 W1181 B1181
      (by decide +kernel) (by decide +kernel) rfl T1181,
    PublishedFull.of_table (stencil models[8]! 2407) P1182 W1182 B1182
      (by decide +kernel) (by decide +kernel) rfl T1182,
    PublishedFull.of_table (stencil models[8]! 6781) P1183 W1183 B1183
      (by decide +kernel) (by decide +kernel) rfl T1183,
    PublishedFull.of_table (stencil models[8]! 955) P1184 W1184 B1184
      (by decide +kernel) (by decide +kernel) rfl T1184,
    PublishedFull.of_table (stencil models[8]! 2413) P1185 W1185 B1185
      (by decide +kernel) (by decide +kernel) rfl T1185,
    PublishedFull.of_table (stencil models[8]! 6787) P1186 W1186 B1186
      (by decide +kernel) (by decide +kernel) rfl T1186,
    PublishedFull.of_table (stencil models[8]! 3133) P1187 W1187 B1187
      (by decide +kernel) (by decide +kernel) rfl T1187,
    PublishedFull.of_table (stencil models[8]! 7507) P1188 W1188 B1188
      (by decide +kernel) (by decide +kernel) rfl T1188,
    PublishedFull.of_table (stencil models[8]! 8965) P1189 W1189 B1189
      (by decide +kernel) (by decide +kernel) rfl T1189,
    PublishedFull.of_table (stencil models[8]! 4513) P1190 W1190 B1190
      (by decide +kernel) (by decide +kernel) rfl T1190,
    PublishedFull.of_table (stencil models[8]! 4518) P1191 W1191 B1191
      (by decide +kernel) (by decide +kernel) rfl T1191,
    PublishedFull.of_table (stencil models[8]! 4519) P1192 W1192 B1192
      (by decide +kernel) (by decide +kernel) rfl T1192,
    PublishedFull.of_table (stencil models[8]! 4753) P1193 W1193 B1193
      (by decide +kernel) (by decide +kernel) rfl T1193,
    PublishedFull.of_table (stencil models[8]! 5239) P1194 W1194 B1194
      (by decide +kernel) (by decide +kernel) rfl T1194,
    PublishedFull.of_table (stencil models[8]! 11071) P1195 W1195 B1195
      (by decide +kernel) (by decide +kernel) rfl T1195,
    PublishedFull.of_table (stencil models[8]! 13260) P1196 W1196 B1196
      (by decide +kernel) (by decide +kernel) rfl T1196,
    PublishedFull.of_table (stencil models[8]! 13261) P1197 W1197 B1197
      (by decide +kernel) (by decide +kernel) rfl T1197,
    PublishedFull.of_table (stencil models[8]! 13267) P1198 W1198 B1198
      (by decide +kernel) (by decide +kernel) rfl T1198,
    PublishedFull.of_table (stencil models[8]! 13501) P1199 W1199 B1199
      (by decide +kernel) (by decide +kernel) rfl T1199,
    PublishedFull.of_table (stencil models[8]! 13987) P1200 W1200 B1200
      (by decide +kernel) (by decide +kernel) rfl T1200,
    PublishedFull.of_table (stencil models[8]! 15445) P1201 W1201 B1201
      (by decide +kernel) (by decide +kernel) rfl T1201,
    PublishedFull.of_table (stencil models[8]! 661) P1202 W1202 B1202
      (by decide +kernel) (by decide +kernel) rfl T1202,
    PublishedFull.of_table (stencil models[8]! 1381) P1203 W1203 B1203
      (by decide +kernel) (by decide +kernel) rfl T1203,
    PublishedFull.of_table (stencil models[8]! 2839) P1204 W1204 B1204
      (by decide +kernel) (by decide +kernel) rfl T1204,
    PublishedFull.of_table (stencil models[8]! 7213) P1205 W1205 B1205
      (by decide +kernel) (by decide +kernel) rfl T1205,
    PublishedFull.of_table (stencil models[8]! 1387) P1206 W1206 B1206
      (by decide +kernel) (by decide +kernel) rfl T1206,
    PublishedFull.of_table (stencil models[8]! 2845) P1207 W1207 B1207
      (by decide +kernel) (by decide +kernel) rfl T1207,
    PublishedFull.of_table (stencil models[8]! 7219) P1208 W1208 B1208
      (by decide +kernel) (by decide +kernel) rfl T1208,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page8
