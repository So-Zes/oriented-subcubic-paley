module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_50

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page9

open GateSheet GateBits

def codes : List Nat := [3565, 7939, 9397, 1630, 1632, 1633, 1651, 1867, 3811, 8185, 1656, 1657, 1872, 1873, 3816, 3817, 8190, 8191, 3835, 8209, 4051, 8425, 10369, 4573, 4789, 5275, 11107, 4807, 5293, 11125, 5509, 11341, 11827, 13288, 13294, 13312, 13528, 14014, 15472, 13297, 13315, 13531, 14017, 15475]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 3565) P1209 W1209 B1209
      (by decide +kernel) (by decide +kernel) rfl T1209,
    PublishedFull.of_table (stencil models[8]! 7939) P1210 W1210 B1210
      (by decide +kernel) (by decide +kernel) rfl T1210,
    PublishedFull.of_table (stencil models[8]! 9397) P1211 W1211 B1211
      (by decide +kernel) (by decide +kernel) rfl T1211,
    PublishedFull.of_table (stencil models[8]! 1630) P1212 W1212 B1212
      (by decide +kernel) (by decide +kernel) rfl T1212,
    PublishedFull.of_table (stencil models[8]! 1632) P1213 W1213 B1213
      (by decide +kernel) (by decide +kernel) rfl T1213,
    PublishedFull.of_table (stencil models[8]! 1633) P1214 W1214 B1214
      (by decide +kernel) (by decide +kernel) rfl T1214,
    PublishedFull.of_table (stencil models[8]! 1651) P1215 W1215 B1215
      (by decide +kernel) (by decide +kernel) rfl T1215,
    PublishedFull.of_table (stencil models[8]! 1867) P1216 W1216 B1216
      (by decide +kernel) (by decide +kernel) rfl T1216,
    PublishedFull.of_table (stencil models[8]! 3811) P1217 W1217 B1217
      (by decide +kernel) (by decide +kernel) rfl T1217,
    PublishedFull.of_table (stencil models[8]! 8185) P1218 W1218 B1218
      (by decide +kernel) (by decide +kernel) rfl T1218,
    PublishedFull.of_table (stencil models[8]! 1656) P1219 W1219 B1219
      (by decide +kernel) (by decide +kernel) rfl T1219,
    PublishedFull.of_table (stencil models[8]! 1657) P1220 W1220 B1220
      (by decide +kernel) (by decide +kernel) rfl T1220,
    PublishedFull.of_table (stencil models[8]! 1872) P1221 W1221 B1221
      (by decide +kernel) (by decide +kernel) rfl T1221,
    PublishedFull.of_table (stencil models[8]! 1873) P1222 W1222 B1222
      (by decide +kernel) (by decide +kernel) rfl T1222,
    PublishedFull.of_table (stencil models[8]! 3816) P1223 W1223 B1223
      (by decide +kernel) (by decide +kernel) rfl T1223,
    PublishedFull.of_table (stencil models[8]! 3817) P1224 W1224 B1224
      (by decide +kernel) (by decide +kernel) rfl T1224,
    PublishedFull.of_table (stencil models[8]! 8190) P1225 W1225 B1225
      (by decide +kernel) (by decide +kernel) rfl T1225,
    PublishedFull.of_table (stencil models[8]! 8191) P1226 W1226 B1226
      (by decide +kernel) (by decide +kernel) rfl T1226,
    PublishedFull.of_table (stencil models[8]! 3835) P1227 W1227 B1227
      (by decide +kernel) (by decide +kernel) rfl T1227,
    PublishedFull.of_table (stencil models[8]! 8209) P1228 W1228 B1228
      (by decide +kernel) (by decide +kernel) rfl T1228,
    PublishedFull.of_table (stencil models[8]! 4051) P1229 W1229 B1229
      (by decide +kernel) (by decide +kernel) rfl T1229,
    PublishedFull.of_table (stencil models[8]! 8425) P1230 W1230 B1230
      (by decide +kernel) (by decide +kernel) rfl T1230,
    PublishedFull.of_table (stencil models[8]! 10369) P1231 W1231 B1231
      (by decide +kernel) (by decide +kernel) rfl T1231,
    PublishedFull.of_table (stencil models[8]! 4573) P1232 W1232 B1232
      (by decide +kernel) (by decide +kernel) rfl T1232,
    PublishedFull.of_table (stencil models[8]! 4789) P1233 W1233 B1233
      (by decide +kernel) (by decide +kernel) rfl T1233,
    PublishedFull.of_table (stencil models[8]! 5275) P1234 W1234 B1234
      (by decide +kernel) (by decide +kernel) rfl T1234,
    PublishedFull.of_table (stencil models[8]! 11107) P1235 W1235 B1235
      (by decide +kernel) (by decide +kernel) rfl T1235,
    PublishedFull.of_table (stencil models[8]! 4807) P1236 W1236 B1236
      (by decide +kernel) (by decide +kernel) rfl T1236,
    PublishedFull.of_table (stencil models[8]! 5293) P1237 W1237 B1237
      (by decide +kernel) (by decide +kernel) rfl T1237,
    PublishedFull.of_table (stencil models[8]! 11125) P1238 W1238 B1238
      (by decide +kernel) (by decide +kernel) rfl T1238,
    PublishedFull.of_table (stencil models[8]! 5509) P1239 W1239 B1239
      (by decide +kernel) (by decide +kernel) rfl T1239,
    PublishedFull.of_table (stencil models[8]! 11341) P1240 W1240 B1240
      (by decide +kernel) (by decide +kernel) rfl T1240,
    PublishedFull.of_table (stencil models[8]! 11827) P1241 W1241 B1241
      (by decide +kernel) (by decide +kernel) rfl T1241,
    PublishedFull.of_table (stencil models[8]! 13288) P1242 W1242 B1242
      (by decide +kernel) (by decide +kernel) rfl T1242,
    PublishedFull.of_table (stencil models[8]! 13294) P1243 W1243 B1243
      (by decide +kernel) (by decide +kernel) rfl T1243,
    PublishedFull.of_table (stencil models[8]! 13312) P1244 W1244 B1244
      (by decide +kernel) (by decide +kernel) rfl T1244,
    PublishedFull.of_table (stencil models[8]! 13528) P1245 W1245 B1245
      (by decide +kernel) (by decide +kernel) rfl T1245,
    PublishedFull.of_table (stencil models[8]! 14014) P1246 W1246 B1246
      (by decide +kernel) (by decide +kernel) rfl T1246,
    PublishedFull.of_table (stencil models[8]! 15472) P1247 W1247 B1247
      (by decide +kernel) (by decide +kernel) rfl T1247,
    PublishedFull.of_table (stencil models[8]! 13297) P1248 W1248 B1248
      (by decide +kernel) (by decide +kernel) rfl T1248,
    PublishedFull.of_table (stencil models[8]! 13315) P1249 W1249 B1249
      (by decide +kernel) (by decide +kernel) rfl T1249,
    PublishedFull.of_table (stencil models[8]! 13531) P1250 W1250 B1250
      (by decide +kernel) (by decide +kernel) rfl T1250,
    PublishedFull.of_table (stencil models[8]! 14017) P1251 W1251 B1251
      (by decide +kernel) (by decide +kernel) rfl T1251,
    PublishedFull.of_table (stencil models[8]! 15475) P1252 W1252 B1252
      (by decide +kernel) (by decide +kernel) rfl T1252,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page9
