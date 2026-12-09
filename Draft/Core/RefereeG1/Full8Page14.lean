module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_52
public import Draft.Parts.Tables.GateG1_53

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page14

open GateSheet GateBits

def codes : List Nat := [1638, 1639, 1641, 1642, 1665, 1666, 1881, 1882, 3825, 3826, 8199, 8200, 4581, 4582, 4797, 4798, 5283, 5284, 11115, 11116, 13303, 13305, 13306, 13330, 13546, 14031, 14032, 15489, 15490, 2043, 4959, 4960, 5931, 14679, 17595, 1677, 1678, 1683, 1684, 3861, 3862, 8235, 8236, 4591]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 1638) P1429 W1429 B1429
      (by decide +kernel) (by decide +kernel) rfl T1429,
    PublishedFull.of_table (stencil models[8]! 1639) P1430 W1430 B1430
      (by decide +kernel) (by decide +kernel) rfl T1430,
    PublishedFull.of_table (stencil models[8]! 1641) P1431 W1431 B1431
      (by decide +kernel) (by decide +kernel) rfl T1431,
    PublishedFull.of_table (stencil models[8]! 1642) P1432 W1432 B1432
      (by decide +kernel) (by decide +kernel) rfl T1432,
    PublishedFull.of_table (stencil models[8]! 1665) P1433 W1433 B1433
      (by decide +kernel) (by decide +kernel) rfl T1433,
    PublishedFull.of_table (stencil models[8]! 1666) P1434 W1434 B1434
      (by decide +kernel) (by decide +kernel) rfl T1434,
    PublishedFull.of_table (stencil models[8]! 1881) P1435 W1435 B1435
      (by decide +kernel) (by decide +kernel) rfl T1435,
    PublishedFull.of_table (stencil models[8]! 1882) P1436 W1436 B1436
      (by decide +kernel) (by decide +kernel) rfl T1436,
    PublishedFull.of_table (stencil models[8]! 3825) P1437 W1437 B1437
      (by decide +kernel) (by decide +kernel) rfl T1437,
    PublishedFull.of_table (stencil models[8]! 3826) P1438 W1438 B1438
      (by decide +kernel) (by decide +kernel) rfl T1438,
    PublishedFull.of_table (stencil models[8]! 8199) P1439 W1439 B1439
      (by decide +kernel) (by decide +kernel) rfl T1439,
    PublishedFull.of_table (stencil models[8]! 8200) P1440 W1440 B1440
      (by decide +kernel) (by decide +kernel) rfl T1440,
    PublishedFull.of_table (stencil models[8]! 4581) P1441 W1441 B1441
      (by decide +kernel) (by decide +kernel) rfl T1441,
    PublishedFull.of_table (stencil models[8]! 4582) P1442 W1442 B1442
      (by decide +kernel) (by decide +kernel) rfl T1442,
    PublishedFull.of_table (stencil models[8]! 4797) P1443 W1443 B1443
      (by decide +kernel) (by decide +kernel) rfl T1443,
    PublishedFull.of_table (stencil models[8]! 4798) P1444 W1444 B1444
      (by decide +kernel) (by decide +kernel) rfl T1444,
    PublishedFull.of_table (stencil models[8]! 5283) P1445 W1445 B1445
      (by decide +kernel) (by decide +kernel) rfl T1445,
    PublishedFull.of_table (stencil models[8]! 5284) P1446 W1446 B1446
      (by decide +kernel) (by decide +kernel) rfl T1446,
    PublishedFull.of_table (stencil models[8]! 11115) P1447 W1447 B1447
      (by decide +kernel) (by decide +kernel) rfl T1447,
    PublishedFull.of_table (stencil models[8]! 11116) P1448 W1448 B1448
      (by decide +kernel) (by decide +kernel) rfl T1448,
    PublishedFull.of_table (stencil models[8]! 13303) P1449 W1449 B1449
      (by decide +kernel) (by decide +kernel) rfl T1449,
    PublishedFull.of_table (stencil models[8]! 13305) P1450 W1450 B1450
      (by decide +kernel) (by decide +kernel) rfl T1450,
    PublishedFull.of_table (stencil models[8]! 13306) P1451 W1451 B1451
      (by decide +kernel) (by decide +kernel) rfl T1451,
    PublishedFull.of_table (stencil models[8]! 13330) P1452 W1452 B1452
      (by decide +kernel) (by decide +kernel) rfl T1452,
    PublishedFull.of_table (stencil models[8]! 13546) P1453 W1453 B1453
      (by decide +kernel) (by decide +kernel) rfl T1453,
    PublishedFull.of_table (stencil models[8]! 14031) P1454 W1454 B1454
      (by decide +kernel) (by decide +kernel) rfl T1454,
    PublishedFull.of_table (stencil models[8]! 14032) P1455 W1455 B1455
      (by decide +kernel) (by decide +kernel) rfl T1455,
    PublishedFull.of_table (stencil models[8]! 15489) P1456 W1456 B1456
      (by decide +kernel) (by decide +kernel) rfl T1456,
    PublishedFull.of_table (stencil models[8]! 15490) P1457 W1457 B1457
      (by decide +kernel) (by decide +kernel) rfl T1457,
    PublishedFull.of_table (stencil models[8]! 2043) P1458 W1458 B1458
      (by decide +kernel) (by decide +kernel) rfl T1458,
    PublishedFull.of_table (stencil models[8]! 4959) P1459 W1459 B1459
      (by decide +kernel) (by decide +kernel) rfl T1459,
    PublishedFull.of_table (stencil models[8]! 4960) P1460 W1460 B1460
      (by decide +kernel) (by decide +kernel) rfl T1460,
    PublishedFull.of_table (stencil models[8]! 5931) P1461 W1461 B1461
      (by decide +kernel) (by decide +kernel) rfl T1461,
    PublishedFull.of_table (stencil models[8]! 14679) P1462 W1462 B1462
      (by decide +kernel) (by decide +kernel) rfl T1462,
    PublishedFull.of_table (stencil models[8]! 17595) P1463 W1463 B1463
      (by decide +kernel) (by decide +kernel) rfl T1463,
    PublishedFull.of_table (stencil models[8]! 1677) P1464 W1464 B1464
      (by decide +kernel) (by decide +kernel) rfl T1464,
    PublishedFull.of_table (stencil models[8]! 1678) P1465 W1465 B1465
      (by decide +kernel) (by decide +kernel) rfl T1465,
    PublishedFull.of_table (stencil models[8]! 1683) P1466 W1466 B1466
      (by decide +kernel) (by decide +kernel) rfl T1466,
    PublishedFull.of_table (stencil models[8]! 1684) P1467 W1467 B1467
      (by decide +kernel) (by decide +kernel) rfl T1467,
    PublishedFull.of_table (stencil models[8]! 3861) P1468 W1468 B1468
      (by decide +kernel) (by decide +kernel) rfl T1468,
    PublishedFull.of_table (stencil models[8]! 3862) P1469 W1469 B1469
      (by decide +kernel) (by decide +kernel) rfl T1469,
    PublishedFull.of_table (stencil models[8]! 8235) P1470 W1470 B1470
      (by decide +kernel) (by decide +kernel) rfl T1470,
    PublishedFull.of_table (stencil models[8]! 8236) P1471 W1471 B1471
      (by decide +kernel) (by decide +kernel) rfl T1471,
    PublishedFull.of_table (stencil models[8]! 4591) P1472 W1472 B1472
      (by decide +kernel) (by decide +kernel) rfl T1472,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page14
