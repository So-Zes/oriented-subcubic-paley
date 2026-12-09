module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_51

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page11

open GateSheet GateBits

def codes : List Nat := [2414, 6788, 2648, 7022, 3134, 7508, 8966, 659, 2837, 7211, 680, 686, 1388, 2846, 7220, 2864, 7238, 3566, 7940, 9398, 1658, 3836, 8210, 4052, 8426, 4565, 4781, 5267, 11099, 4568, 4574, 4790, 4808, 5294, 11126, 5510, 11342, 11828, 13286, 13313, 13529, 15473, 13316, 13322]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 2414) P1297 W1297 B1297
      (by decide +kernel) (by decide +kernel) rfl T1297,
    PublishedFull.of_table (stencil models[8]! 6788) P1298 W1298 B1298
      (by decide +kernel) (by decide +kernel) rfl T1298,
    PublishedFull.of_table (stencil models[8]! 2648) P1299 W1299 B1299
      (by decide +kernel) (by decide +kernel) rfl T1299,
    PublishedFull.of_table (stencil models[8]! 7022) P1300 W1300 B1300
      (by decide +kernel) (by decide +kernel) rfl T1300,
    PublishedFull.of_table (stencil models[8]! 3134) P1301 W1301 B1301
      (by decide +kernel) (by decide +kernel) rfl T1301,
    PublishedFull.of_table (stencil models[8]! 7508) P1302 W1302 B1302
      (by decide +kernel) (by decide +kernel) rfl T1302,
    PublishedFull.of_table (stencil models[8]! 8966) P1303 W1303 B1303
      (by decide +kernel) (by decide +kernel) rfl T1303,
    PublishedFull.of_table (stencil models[8]! 659) P1304 W1304 B1304
      (by decide +kernel) (by decide +kernel) rfl T1304,
    PublishedFull.of_table (stencil models[8]! 2837) P1305 W1305 B1305
      (by decide +kernel) (by decide +kernel) rfl T1305,
    PublishedFull.of_table (stencil models[8]! 7211) P1306 W1306 B1306
      (by decide +kernel) (by decide +kernel) rfl T1306,
    PublishedFull.of_table (stencil models[8]! 680) P1307 W1307 B1307
      (by decide +kernel) (by decide +kernel) rfl T1307,
    PublishedFull.of_table (stencil models[8]! 686) P1308 W1308 B1308
      (by decide +kernel) (by decide +kernel) rfl T1308,
    PublishedFull.of_table (stencil models[8]! 1388) P1309 W1309 B1309
      (by decide +kernel) (by decide +kernel) rfl T1309,
    PublishedFull.of_table (stencil models[8]! 2846) P1310 W1310 B1310
      (by decide +kernel) (by decide +kernel) rfl T1310,
    PublishedFull.of_table (stencil models[8]! 7220) P1311 W1311 B1311
      (by decide +kernel) (by decide +kernel) rfl T1311,
    PublishedFull.of_table (stencil models[8]! 2864) P1312 W1312 B1312
      (by decide +kernel) (by decide +kernel) rfl T1312,
    PublishedFull.of_table (stencil models[8]! 7238) P1313 W1313 B1313
      (by decide +kernel) (by decide +kernel) rfl T1313,
    PublishedFull.of_table (stencil models[8]! 3566) P1314 W1314 B1314
      (by decide +kernel) (by decide +kernel) rfl T1314,
    PublishedFull.of_table (stencil models[8]! 7940) P1315 W1315 B1315
      (by decide +kernel) (by decide +kernel) rfl T1315,
    PublishedFull.of_table (stencil models[8]! 9398) P1316 W1316 B1316
      (by decide +kernel) (by decide +kernel) rfl T1316,
    PublishedFull.of_table (stencil models[8]! 1658) P1317 W1317 B1317
      (by decide +kernel) (by decide +kernel) rfl T1317,
    PublishedFull.of_table (stencil models[8]! 3836) P1318 W1318 B1318
      (by decide +kernel) (by decide +kernel) rfl T1318,
    PublishedFull.of_table (stencil models[8]! 8210) P1319 W1319 B1319
      (by decide +kernel) (by decide +kernel) rfl T1319,
    PublishedFull.of_table (stencil models[8]! 4052) P1320 W1320 B1320
      (by decide +kernel) (by decide +kernel) rfl T1320,
    PublishedFull.of_table (stencil models[8]! 8426) P1321 W1321 B1321
      (by decide +kernel) (by decide +kernel) rfl T1321,
    PublishedFull.of_table (stencil models[8]! 4565) P1322 W1322 B1322
      (by decide +kernel) (by decide +kernel) rfl T1322,
    PublishedFull.of_table (stencil models[8]! 4781) P1323 W1323 B1323
      (by decide +kernel) (by decide +kernel) rfl T1323,
    PublishedFull.of_table (stencil models[8]! 5267) P1324 W1324 B1324
      (by decide +kernel) (by decide +kernel) rfl T1324,
    PublishedFull.of_table (stencil models[8]! 11099) P1325 W1325 B1325
      (by decide +kernel) (by decide +kernel) rfl T1325,
    PublishedFull.of_table (stencil models[8]! 4568) P1326 W1326 B1326
      (by decide +kernel) (by decide +kernel) rfl T1326,
    PublishedFull.of_table (stencil models[8]! 4574) P1327 W1327 B1327
      (by decide +kernel) (by decide +kernel) rfl T1327,
    PublishedFull.of_table (stencil models[8]! 4790) P1328 W1328 B1328
      (by decide +kernel) (by decide +kernel) rfl T1328,
    PublishedFull.of_table (stencil models[8]! 4808) P1329 W1329 B1329
      (by decide +kernel) (by decide +kernel) rfl T1329,
    PublishedFull.of_table (stencil models[8]! 5294) P1330 W1330 B1330
      (by decide +kernel) (by decide +kernel) rfl T1330,
    PublishedFull.of_table (stencil models[8]! 11126) P1331 W1331 B1331
      (by decide +kernel) (by decide +kernel) rfl T1331,
    PublishedFull.of_table (stencil models[8]! 5510) P1332 W1332 B1332
      (by decide +kernel) (by decide +kernel) rfl T1332,
    PublishedFull.of_table (stencil models[8]! 11342) P1333 W1333 B1333
      (by decide +kernel) (by decide +kernel) rfl T1333,
    PublishedFull.of_table (stencil models[8]! 11828) P1334 W1334 B1334
      (by decide +kernel) (by decide +kernel) rfl T1334,
    PublishedFull.of_table (stencil models[8]! 13286) P1335 W1335 B1335
      (by decide +kernel) (by decide +kernel) rfl T1335,
    PublishedFull.of_table (stencil models[8]! 13313) P1336 W1336 B1336
      (by decide +kernel) (by decide +kernel) rfl T1336,
    PublishedFull.of_table (stencil models[8]! 13529) P1337 W1337 B1337
      (by decide +kernel) (by decide +kernel) rfl T1337,
    PublishedFull.of_table (stencil models[8]! 15473) P1338 W1338 B1338
      (by decide +kernel) (by decide +kernel) rfl T1338,
    PublishedFull.of_table (stencil models[8]! 13316) P1339 W1339 B1339
      (by decide +kernel) (by decide +kernel) rfl T1339,
    PublishedFull.of_table (stencil models[8]! 13322) P1340 W1340 B1340
      (by decide +kernel) (by decide +kernel) rfl T1340,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page11
