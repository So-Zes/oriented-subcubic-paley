module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_54

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page16

open GateSheet GateBits

def codes : List Nat := [13774, 13780, 13798, 14499, 14500, 15957, 15958, 5995, 5998, 6003, 6004, 6021, 6022, 6237, 6238, 12556, 14743, 14746, 14751, 14752, 14769, 14770, 14985, 14986, 16930, 17659, 17662, 17667, 17668, 17685, 17686, 17901, 17902, 18388, 6399, 6400, 15147, 15148, 18063, 18064, 224, 467, 2411, 6785]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 13774) P1517 W1517 B1517
      (by decide +kernel) (by decide +kernel) rfl T1517,
    PublishedFull.of_table (stencil models[8]! 13780) P1518 W1518 B1518
      (by decide +kernel) (by decide +kernel) rfl T1518,
    PublishedFull.of_table (stencil models[8]! 13798) P1519 W1519 B1519
      (by decide +kernel) (by decide +kernel) rfl T1519,
    PublishedFull.of_table (stencil models[8]! 14499) P1520 W1520 B1520
      (by decide +kernel) (by decide +kernel) rfl T1520,
    PublishedFull.of_table (stencil models[8]! 14500) P1521 W1521 B1521
      (by decide +kernel) (by decide +kernel) rfl T1521,
    PublishedFull.of_table (stencil models[8]! 15957) P1522 W1522 B1522
      (by decide +kernel) (by decide +kernel) rfl T1522,
    PublishedFull.of_table (stencil models[8]! 15958) P1523 W1523 B1523
      (by decide +kernel) (by decide +kernel) rfl T1523,
    PublishedFull.of_table (stencil models[8]! 5995) P1524 W1524 B1524
      (by decide +kernel) (by decide +kernel) rfl T1524,
    PublishedFull.of_table (stencil models[8]! 5998) P1525 W1525 B1525
      (by decide +kernel) (by decide +kernel) rfl T1525,
    PublishedFull.of_table (stencil models[8]! 6003) P1526 W1526 B1526
      (by decide +kernel) (by decide +kernel) rfl T1526,
    PublishedFull.of_table (stencil models[8]! 6004) P1527 W1527 B1527
      (by decide +kernel) (by decide +kernel) rfl T1527,
    PublishedFull.of_table (stencil models[8]! 6021) P1528 W1528 B1528
      (by decide +kernel) (by decide +kernel) rfl T1528,
    PublishedFull.of_table (stencil models[8]! 6022) P1529 W1529 B1529
      (by decide +kernel) (by decide +kernel) rfl T1529,
    PublishedFull.of_table (stencil models[8]! 6237) P1530 W1530 B1530
      (by decide +kernel) (by decide +kernel) rfl T1530,
    PublishedFull.of_table (stencil models[8]! 6238) P1531 W1531 B1531
      (by decide +kernel) (by decide +kernel) rfl T1531,
    PublishedFull.of_table (stencil models[8]! 12556) P1532 W1532 B1532
      (by decide +kernel) (by decide +kernel) rfl T1532,
    PublishedFull.of_table (stencil models[8]! 14743) P1533 W1533 B1533
      (by decide +kernel) (by decide +kernel) rfl T1533,
    PublishedFull.of_table (stencil models[8]! 14746) P1534 W1534 B1534
      (by decide +kernel) (by decide +kernel) rfl T1534,
    PublishedFull.of_table (stencil models[8]! 14751) P1535 W1535 B1535
      (by decide +kernel) (by decide +kernel) rfl T1535,
    PublishedFull.of_table (stencil models[8]! 14752) P1536 W1536 B1536
      (by decide +kernel) (by decide +kernel) rfl T1536,
    PublishedFull.of_table (stencil models[8]! 14769) P1537 W1537 B1537
      (by decide +kernel) (by decide +kernel) rfl T1537,
    PublishedFull.of_table (stencil models[8]! 14770) P1538 W1538 B1538
      (by decide +kernel) (by decide +kernel) rfl T1538,
    PublishedFull.of_table (stencil models[8]! 14985) P1539 W1539 B1539
      (by decide +kernel) (by decide +kernel) rfl T1539,
    PublishedFull.of_table (stencil models[8]! 14986) P1540 W1540 B1540
      (by decide +kernel) (by decide +kernel) rfl T1540,
    PublishedFull.of_table (stencil models[8]! 16930) P1541 W1541 B1541
      (by decide +kernel) (by decide +kernel) rfl T1541,
    PublishedFull.of_table (stencil models[8]! 17659) P1542 W1542 B1542
      (by decide +kernel) (by decide +kernel) rfl T1542,
    PublishedFull.of_table (stencil models[8]! 17662) P1543 W1543 B1543
      (by decide +kernel) (by decide +kernel) rfl T1543,
    PublishedFull.of_table (stencil models[8]! 17667) P1544 W1544 B1544
      (by decide +kernel) (by decide +kernel) rfl T1544,
    PublishedFull.of_table (stencil models[8]! 17668) P1545 W1545 B1545
      (by decide +kernel) (by decide +kernel) rfl T1545,
    PublishedFull.of_table (stencil models[8]! 17685) P1546 W1546 B1546
      (by decide +kernel) (by decide +kernel) rfl T1546,
    PublishedFull.of_table (stencil models[8]! 17686) P1547 W1547 B1547
      (by decide +kernel) (by decide +kernel) rfl T1547,
    PublishedFull.of_table (stencil models[8]! 17901) P1548 W1548 B1548
      (by decide +kernel) (by decide +kernel) rfl T1548,
    PublishedFull.of_table (stencil models[8]! 17902) P1549 W1549 B1549
      (by decide +kernel) (by decide +kernel) rfl T1549,
    PublishedFull.of_table (stencil models[8]! 18388) P1550 W1550 B1550
      (by decide +kernel) (by decide +kernel) rfl T1550,
    PublishedFull.of_table (stencil models[8]! 6399) P1551 W1551 B1551
      (by decide +kernel) (by decide +kernel) rfl T1551,
    PublishedFull.of_table (stencil models[8]! 6400) P1552 W1552 B1552
      (by decide +kernel) (by decide +kernel) rfl T1552,
    PublishedFull.of_table (stencil models[8]! 15147) P1553 W1553 B1553
      (by decide +kernel) (by decide +kernel) rfl T1553,
    PublishedFull.of_table (stencil models[8]! 15148) P1554 W1554 B1554
      (by decide +kernel) (by decide +kernel) rfl T1554,
    PublishedFull.of_table (stencil models[8]! 18063) P1555 W1555 B1555
      (by decide +kernel) (by decide +kernel) rfl T1555,
    PublishedFull.of_table (stencil models[8]! 18064) P1556 W1556 B1556
      (by decide +kernel) (by decide +kernel) rfl T1556,
    PublishedFull.of_table (stencil models[8]! 224) P1557 W1557 B1557
      (by decide +kernel) (by decide +kernel) rfl T1557,
    PublishedFull.of_table (stencil models[8]! 467) P1558 W1558 B1558
      (by decide +kernel) (by decide +kernel) rfl T1558,
    PublishedFull.of_table (stencil models[8]! 2411) P1559 W1559 B1559
      (by decide +kernel) (by decide +kernel) rfl T1559,
    PublishedFull.of_table (stencil models[8]! 6785) P1560 W1560 B1560
      (by decide +kernel) (by decide +kernel) rfl T1560,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page16
