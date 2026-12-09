module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_51
public import Draft.Parts.Tables.GateG1_52

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page12

open GateSheet GateBits

def codes : List Nat := [13538, 13556, 14042, 15500, 14258, 15716, 16202, 159, 213, 214, 429, 430, 915, 916, 6747, 6748, 591, 1563, 13227, 223, 231, 232, 466, 951, 952, 2410, 6783, 6784, 628, 1599, 4516, 13182, 13263, 13264, 655, 663, 664, 682, 1383, 1384, 2842, 7215, 7216, 1627]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 13538) P1341 W1341 B1341
      (by decide +kernel) (by decide +kernel) rfl T1341,
    PublishedFull.of_table (stencil models[8]! 13556) P1342 W1342 B1342
      (by decide +kernel) (by decide +kernel) rfl T1342,
    PublishedFull.of_table (stencil models[8]! 14042) P1343 W1343 B1343
      (by decide +kernel) (by decide +kernel) rfl T1343,
    PublishedFull.of_table (stencil models[8]! 15500) P1344 W1344 B1344
      (by decide +kernel) (by decide +kernel) rfl T1344,
    PublishedFull.of_table (stencil models[8]! 14258) P1345 W1345 B1345
      (by decide +kernel) (by decide +kernel) rfl T1345,
    PublishedFull.of_table (stencil models[8]! 15716) P1346 W1346 B1346
      (by decide +kernel) (by decide +kernel) rfl T1346,
    PublishedFull.of_table (stencil models[8]! 16202) P1347 W1347 B1347
      (by decide +kernel) (by decide +kernel) rfl T1347,
    PublishedFull.of_table (stencil models[8]! 159) P1348 W1348 B1348
      (by decide +kernel) (by decide +kernel) rfl T1348,
    PublishedFull.of_table (stencil models[8]! 213) P1349 W1349 B1349
      (by decide +kernel) (by decide +kernel) rfl T1349,
    PublishedFull.of_table (stencil models[8]! 214) P1350 W1350 B1350
      (by decide +kernel) (by decide +kernel) rfl T1350,
    PublishedFull.of_table (stencil models[8]! 429) P1351 W1351 B1351
      (by decide +kernel) (by decide +kernel) rfl T1351,
    PublishedFull.of_table (stencil models[8]! 430) P1352 W1352 B1352
      (by decide +kernel) (by decide +kernel) rfl T1352,
    PublishedFull.of_table (stencil models[8]! 915) P1353 W1353 B1353
      (by decide +kernel) (by decide +kernel) rfl T1353,
    PublishedFull.of_table (stencil models[8]! 916) P1354 W1354 B1354
      (by decide +kernel) (by decide +kernel) rfl T1354,
    PublishedFull.of_table (stencil models[8]! 6747) P1355 W1355 B1355
      (by decide +kernel) (by decide +kernel) rfl T1355,
    PublishedFull.of_table (stencil models[8]! 6748) P1356 W1356 B1356
      (by decide +kernel) (by decide +kernel) rfl T1356,
    PublishedFull.of_table (stencil models[8]! 591) P1357 W1357 B1357
      (by decide +kernel) (by decide +kernel) rfl T1357,
    PublishedFull.of_table (stencil models[8]! 1563) P1358 W1358 B1358
      (by decide +kernel) (by decide +kernel) rfl T1358,
    PublishedFull.of_table (stencil models[8]! 13227) P1359 W1359 B1359
      (by decide +kernel) (by decide +kernel) rfl T1359,
    PublishedFull.of_table (stencil models[8]! 223) P1360 W1360 B1360
      (by decide +kernel) (by decide +kernel) rfl T1360,
    PublishedFull.of_table (stencil models[8]! 231) P1361 W1361 B1361
      (by decide +kernel) (by decide +kernel) rfl T1361,
    PublishedFull.of_table (stencil models[8]! 232) P1362 W1362 B1362
      (by decide +kernel) (by decide +kernel) rfl T1362,
    PublishedFull.of_table (stencil models[8]! 466) P1363 W1363 B1363
      (by decide +kernel) (by decide +kernel) rfl T1363,
    PublishedFull.of_table (stencil models[8]! 951) P1364 W1364 B1364
      (by decide +kernel) (by decide +kernel) rfl T1364,
    PublishedFull.of_table (stencil models[8]! 952) P1365 W1365 B1365
      (by decide +kernel) (by decide +kernel) rfl T1365,
    PublishedFull.of_table (stencil models[8]! 2410) P1366 W1366 B1366
      (by decide +kernel) (by decide +kernel) rfl T1366,
    PublishedFull.of_table (stencil models[8]! 6783) P1367 W1367 B1367
      (by decide +kernel) (by decide +kernel) rfl T1367,
    PublishedFull.of_table (stencil models[8]! 6784) P1368 W1368 B1368
      (by decide +kernel) (by decide +kernel) rfl T1368,
    PublishedFull.of_table (stencil models[8]! 628) P1369 W1369 B1369
      (by decide +kernel) (by decide +kernel) rfl T1369,
    PublishedFull.of_table (stencil models[8]! 1599) P1370 W1370 B1370
      (by decide +kernel) (by decide +kernel) rfl T1370,
    PublishedFull.of_table (stencil models[8]! 4516) P1371 W1371 B1371
      (by decide +kernel) (by decide +kernel) rfl T1371,
    PublishedFull.of_table (stencil models[8]! 13182) P1372 W1372 B1372
      (by decide +kernel) (by decide +kernel) rfl T1372,
    PublishedFull.of_table (stencil models[8]! 13263) P1373 W1373 B1373
      (by decide +kernel) (by decide +kernel) rfl T1373,
    PublishedFull.of_table (stencil models[8]! 13264) P1374 W1374 B1374
      (by decide +kernel) (by decide +kernel) rfl T1374,
    PublishedFull.of_table (stencil models[8]! 655) P1375 W1375 B1375
      (by decide +kernel) (by decide +kernel) rfl T1375,
    PublishedFull.of_table (stencil models[8]! 663) P1376 W1376 B1376
      (by decide +kernel) (by decide +kernel) rfl T1376,
    PublishedFull.of_table (stencil models[8]! 664) P1377 W1377 B1377
      (by decide +kernel) (by decide +kernel) rfl T1377,
    PublishedFull.of_table (stencil models[8]! 682) P1378 W1378 B1378
      (by decide +kernel) (by decide +kernel) rfl T1378,
    PublishedFull.of_table (stencil models[8]! 1383) P1379 W1379 B1379
      (by decide +kernel) (by decide +kernel) rfl T1379,
    PublishedFull.of_table (stencil models[8]! 1384) P1380 W1380 B1380
      (by decide +kernel) (by decide +kernel) rfl T1380,
    PublishedFull.of_table (stencil models[8]! 2842) P1381 W1381 B1381
      (by decide +kernel) (by decide +kernel) rfl T1381,
    PublishedFull.of_table (stencil models[8]! 7215) P1382 W1382 B1382
      (by decide +kernel) (by decide +kernel) rfl T1382,
    PublishedFull.of_table (stencil models[8]! 7216) P1383 W1383 B1383
      (by decide +kernel) (by decide +kernel) rfl T1383,
    PublishedFull.of_table (stencil models[8]! 1627) P1384 W1384 B1384
      (by decide +kernel) (by decide +kernel) rfl T1384,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page12
