module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_53
public import Draft.Parts.Tables.GateG1_54

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page15

open GateSheet GateBits

def codes : List Nat := [4594, 4599, 4600, 4834, 5319, 5320, 11151, 11152, 13339, 13341, 13342, 13348, 13582, 14067, 14068, 15525, 15526, 4996, 13744, 5967, 5968, 14715, 14716, 17631, 17632, 2109, 2110, 2115, 2116, 4293, 4294, 8667, 8668, 5023, 5026, 5031, 5032, 5050, 5751, 5752, 11583, 11584, 13771, 13773]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 4594) P1473 W1473 B1473
      (by decide +kernel) (by decide +kernel) rfl T1473,
    PublishedFull.of_table (stencil models[8]! 4599) P1474 W1474 B1474
      (by decide +kernel) (by decide +kernel) rfl T1474,
    PublishedFull.of_table (stencil models[8]! 4600) P1475 W1475 B1475
      (by decide +kernel) (by decide +kernel) rfl T1475,
    PublishedFull.of_table (stencil models[8]! 4834) P1476 W1476 B1476
      (by decide +kernel) (by decide +kernel) rfl T1476,
    PublishedFull.of_table (stencil models[8]! 5319) P1477 W1477 B1477
      (by decide +kernel) (by decide +kernel) rfl T1477,
    PublishedFull.of_table (stencil models[8]! 5320) P1478 W1478 B1478
      (by decide +kernel) (by decide +kernel) rfl T1478,
    PublishedFull.of_table (stencil models[8]! 11151) P1479 W1479 B1479
      (by decide +kernel) (by decide +kernel) rfl T1479,
    PublishedFull.of_table (stencil models[8]! 11152) P1480 W1480 B1480
      (by decide +kernel) (by decide +kernel) rfl T1480,
    PublishedFull.of_table (stencil models[8]! 13339) P1481 W1481 B1481
      (by decide +kernel) (by decide +kernel) rfl T1481,
    PublishedFull.of_table (stencil models[8]! 13341) P1482 W1482 B1482
      (by decide +kernel) (by decide +kernel) rfl T1482,
    PublishedFull.of_table (stencil models[8]! 13342) P1483 W1483 B1483
      (by decide +kernel) (by decide +kernel) rfl T1483,
    PublishedFull.of_table (stencil models[8]! 13348) P1484 W1484 B1484
      (by decide +kernel) (by decide +kernel) rfl T1484,
    PublishedFull.of_table (stencil models[8]! 13582) P1485 W1485 B1485
      (by decide +kernel) (by decide +kernel) rfl T1485,
    PublishedFull.of_table (stencil models[8]! 14067) P1486 W1486 B1486
      (by decide +kernel) (by decide +kernel) rfl T1486,
    PublishedFull.of_table (stencil models[8]! 14068) P1487 W1487 B1487
      (by decide +kernel) (by decide +kernel) rfl T1487,
    PublishedFull.of_table (stencil models[8]! 15525) P1488 W1488 B1488
      (by decide +kernel) (by decide +kernel) rfl T1488,
    PublishedFull.of_table (stencil models[8]! 15526) P1489 W1489 B1489
      (by decide +kernel) (by decide +kernel) rfl T1489,
    PublishedFull.of_table (stencil models[8]! 4996) P1490 W1490 B1490
      (by decide +kernel) (by decide +kernel) rfl T1490,
    PublishedFull.of_table (stencil models[8]! 13744) P1491 W1491 B1491
      (by decide +kernel) (by decide +kernel) rfl T1491,
    PublishedFull.of_table (stencil models[8]! 5967) P1492 W1492 B1492
      (by decide +kernel) (by decide +kernel) rfl T1492,
    PublishedFull.of_table (stencil models[8]! 5968) P1493 W1493 B1493
      (by decide +kernel) (by decide +kernel) rfl T1493,
    PublishedFull.of_table (stencil models[8]! 14715) P1494 W1494 B1494
      (by decide +kernel) (by decide +kernel) rfl T1494,
    PublishedFull.of_table (stencil models[8]! 14716) P1495 W1495 B1495
      (by decide +kernel) (by decide +kernel) rfl T1495,
    PublishedFull.of_table (stencil models[8]! 17631) P1496 W1496 B1496
      (by decide +kernel) (by decide +kernel) rfl T1496,
    PublishedFull.of_table (stencil models[8]! 17632) P1497 W1497 B1497
      (by decide +kernel) (by decide +kernel) rfl T1497,
    PublishedFull.of_table (stencil models[8]! 2109) P1498 W1498 B1498
      (by decide +kernel) (by decide +kernel) rfl T1498,
    PublishedFull.of_table (stencil models[8]! 2110) P1499 W1499 B1499
      (by decide +kernel) (by decide +kernel) rfl T1499,
    PublishedFull.of_table (stencil models[8]! 2115) P1500 W1500 B1500
      (by decide +kernel) (by decide +kernel) rfl T1500,
    PublishedFull.of_table (stencil models[8]! 2116) P1501 W1501 B1501
      (by decide +kernel) (by decide +kernel) rfl T1501,
    PublishedFull.of_table (stencil models[8]! 4293) P1502 W1502 B1502
      (by decide +kernel) (by decide +kernel) rfl T1502,
    PublishedFull.of_table (stencil models[8]! 4294) P1503 W1503 B1503
      (by decide +kernel) (by decide +kernel) rfl T1503,
    PublishedFull.of_table (stencil models[8]! 8667) P1504 W1504 B1504
      (by decide +kernel) (by decide +kernel) rfl T1504,
    PublishedFull.of_table (stencil models[8]! 8668) P1505 W1505 B1505
      (by decide +kernel) (by decide +kernel) rfl T1505,
    PublishedFull.of_table (stencil models[8]! 5023) P1506 W1506 B1506
      (by decide +kernel) (by decide +kernel) rfl T1506,
    PublishedFull.of_table (stencil models[8]! 5026) P1507 W1507 B1507
      (by decide +kernel) (by decide +kernel) rfl T1507,
    PublishedFull.of_table (stencil models[8]! 5031) P1508 W1508 B1508
      (by decide +kernel) (by decide +kernel) rfl T1508,
    PublishedFull.of_table (stencil models[8]! 5032) P1509 W1509 B1509
      (by decide +kernel) (by decide +kernel) rfl T1509,
    PublishedFull.of_table (stencil models[8]! 5050) P1510 W1510 B1510
      (by decide +kernel) (by decide +kernel) rfl T1510,
    PublishedFull.of_table (stencil models[8]! 5751) P1511 W1511 B1511
      (by decide +kernel) (by decide +kernel) rfl T1511,
    PublishedFull.of_table (stencil models[8]! 5752) P1512 W1512 B1512
      (by decide +kernel) (by decide +kernel) rfl T1512,
    PublishedFull.of_table (stencil models[8]! 11583) P1513 W1513 B1513
      (by decide +kernel) (by decide +kernel) rfl T1513,
    PublishedFull.of_table (stencil models[8]! 11584) P1514 W1514 B1514
      (by decide +kernel) (by decide +kernel) rfl T1514,
    PublishedFull.of_table (stencil models[8]! 13771) P1515 W1515 B1515
      (by decide +kernel) (by decide +kernel) rfl T1515,
    PublishedFull.of_table (stencil models[8]! 13773) P1516 W1516 B1516
      (by decide +kernel) (by decide +kernel) rfl T1516,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page15
