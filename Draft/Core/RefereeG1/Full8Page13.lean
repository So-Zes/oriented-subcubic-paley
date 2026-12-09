module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_52

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page13

open GateSheet GateBits

def codes : List Nat := [1635, 1636, 1653, 1654, 1869, 1870, 3814, 8188, 13291, 13299, 13300, 13317, 13318, 13533, 13534, 14020, 15478, 2031, 13695, 235, 237, 238, 478, 963, 964, 2421, 2422, 6796, 640, 1611, 1612, 4446, 4527, 4528, 13276, 667, 669, 670, 694, 1395, 1396, 2853, 2854, 7228]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 1635) P1385 W1385 B1385
      (by decide +kernel) (by decide +kernel) rfl T1385,
    PublishedFull.of_table (stencil models[8]! 1636) P1386 W1386 B1386
      (by decide +kernel) (by decide +kernel) rfl T1386,
    PublishedFull.of_table (stencil models[8]! 1653) P1387 W1387 B1387
      (by decide +kernel) (by decide +kernel) rfl T1387,
    PublishedFull.of_table (stencil models[8]! 1654) P1388 W1388 B1388
      (by decide +kernel) (by decide +kernel) rfl T1388,
    PublishedFull.of_table (stencil models[8]! 1869) P1389 W1389 B1389
      (by decide +kernel) (by decide +kernel) rfl T1389,
    PublishedFull.of_table (stencil models[8]! 1870) P1390 W1390 B1390
      (by decide +kernel) (by decide +kernel) rfl T1390,
    PublishedFull.of_table (stencil models[8]! 3814) P1391 W1391 B1391
      (by decide +kernel) (by decide +kernel) rfl T1391,
    PublishedFull.of_table (stencil models[8]! 8188) P1392 W1392 B1392
      (by decide +kernel) (by decide +kernel) rfl T1392,
    PublishedFull.of_table (stencil models[8]! 13291) P1393 W1393 B1393
      (by decide +kernel) (by decide +kernel) rfl T1393,
    PublishedFull.of_table (stencil models[8]! 13299) P1394 W1394 B1394
      (by decide +kernel) (by decide +kernel) rfl T1394,
    PublishedFull.of_table (stencil models[8]! 13300) P1395 W1395 B1395
      (by decide +kernel) (by decide +kernel) rfl T1395,
    PublishedFull.of_table (stencil models[8]! 13317) P1396 W1396 B1396
      (by decide +kernel) (by decide +kernel) rfl T1396,
    PublishedFull.of_table (stencil models[8]! 13318) P1397 W1397 B1397
      (by decide +kernel) (by decide +kernel) rfl T1397,
    PublishedFull.of_table (stencil models[8]! 13533) P1398 W1398 B1398
      (by decide +kernel) (by decide +kernel) rfl T1398,
    PublishedFull.of_table (stencil models[8]! 13534) P1399 W1399 B1399
      (by decide +kernel) (by decide +kernel) rfl T1399,
    PublishedFull.of_table (stencil models[8]! 14020) P1400 W1400 B1400
      (by decide +kernel) (by decide +kernel) rfl T1400,
    PublishedFull.of_table (stencil models[8]! 15478) P1401 W1401 B1401
      (by decide +kernel) (by decide +kernel) rfl T1401,
    PublishedFull.of_table (stencil models[8]! 2031) P1402 W1402 B1402
      (by decide +kernel) (by decide +kernel) rfl T1402,
    PublishedFull.of_table (stencil models[8]! 13695) P1403 W1403 B1403
      (by decide +kernel) (by decide +kernel) rfl T1403,
    PublishedFull.of_table (stencil models[8]! 235) P1404 W1404 B1404
      (by decide +kernel) (by decide +kernel) rfl T1404,
    PublishedFull.of_table (stencil models[8]! 237) P1405 W1405 B1405
      (by decide +kernel) (by decide +kernel) rfl T1405,
    PublishedFull.of_table (stencil models[8]! 238) P1406 W1406 B1406
      (by decide +kernel) (by decide +kernel) rfl T1406,
    PublishedFull.of_table (stencil models[8]! 478) P1407 W1407 B1407
      (by decide +kernel) (by decide +kernel) rfl T1407,
    PublishedFull.of_table (stencil models[8]! 963) P1408 W1408 B1408
      (by decide +kernel) (by decide +kernel) rfl T1408,
    PublishedFull.of_table (stencil models[8]! 964) P1409 W1409 B1409
      (by decide +kernel) (by decide +kernel) rfl T1409,
    PublishedFull.of_table (stencil models[8]! 2421) P1410 W1410 B1410
      (by decide +kernel) (by decide +kernel) rfl T1410,
    PublishedFull.of_table (stencil models[8]! 2422) P1411 W1411 B1411
      (by decide +kernel) (by decide +kernel) rfl T1411,
    PublishedFull.of_table (stencil models[8]! 6796) P1412 W1412 B1412
      (by decide +kernel) (by decide +kernel) rfl T1412,
    PublishedFull.of_table (stencil models[8]! 640) P1413 W1413 B1413
      (by decide +kernel) (by decide +kernel) rfl T1413,
    PublishedFull.of_table (stencil models[8]! 1611) P1414 W1414 B1414
      (by decide +kernel) (by decide +kernel) rfl T1414,
    PublishedFull.of_table (stencil models[8]! 1612) P1415 W1415 B1415
      (by decide +kernel) (by decide +kernel) rfl T1415,
    PublishedFull.of_table (stencil models[8]! 4446) P1416 W1416 B1416
      (by decide +kernel) (by decide +kernel) rfl T1416,
    PublishedFull.of_table (stencil models[8]! 4527) P1417 W1417 B1417
      (by decide +kernel) (by decide +kernel) rfl T1417,
    PublishedFull.of_table (stencil models[8]! 4528) P1418 W1418 B1418
      (by decide +kernel) (by decide +kernel) rfl T1418,
    PublishedFull.of_table (stencil models[8]! 13276) P1419 W1419 B1419
      (by decide +kernel) (by decide +kernel) rfl T1419,
    PublishedFull.of_table (stencil models[8]! 667) P1420 W1420 B1420
      (by decide +kernel) (by decide +kernel) rfl T1420,
    PublishedFull.of_table (stencil models[8]! 669) P1421 W1421 B1421
      (by decide +kernel) (by decide +kernel) rfl T1421,
    PublishedFull.of_table (stencil models[8]! 670) P1422 W1422 B1422
      (by decide +kernel) (by decide +kernel) rfl T1422,
    PublishedFull.of_table (stencil models[8]! 694) P1423 W1423 B1423
      (by decide +kernel) (by decide +kernel) rfl T1423,
    PublishedFull.of_table (stencil models[8]! 1395) P1424 W1424 B1424
      (by decide +kernel) (by decide +kernel) rfl T1424,
    PublishedFull.of_table (stencil models[8]! 1396) P1425 W1425 B1425
      (by decide +kernel) (by decide +kernel) rfl T1425,
    PublishedFull.of_table (stencil models[8]! 2853) P1426 W1426 B1426
      (by decide +kernel) (by decide +kernel) rfl T1426,
    PublishedFull.of_table (stencil models[8]! 2854) P1427 W1427 B1427
      (by decide +kernel) (by decide +kernel) rfl T1427,
    PublishedFull.of_table (stencil models[8]! 7228) P1428 W1428 B1428
      (by decide +kernel) (by decide +kernel) rfl T1428,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page13
