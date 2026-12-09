module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_54
public import Draft.Parts.Tables.GateG1_55
public import Draft.Parts.Tables.GateG1_56
public import Draft.Parts.Tables.GateG1_57
public import Draft.Parts.Tables.GateG1_58
public import Draft.Parts.Tables.GateG1_59

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page17

open GateSheet GateBits

def codes : List Nat := [236, 239, 479, 965, 2423, 6797, 668, 695, 2855, 7229, 1667, 4583, 13331, 707, 713, 2891, 7265, 1679, 1685, 3863, 8237, 4592, 4595, 4601, 4835, 5321, 11153, 13340, 13343, 13349, 13583, 14069, 15527, 2117, 4295, 8669, 5024, 5033, 5051, 5753, 11585, 13772, 13781, 13799]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 236) P1561 W1561 B1561
      (by decide +kernel) (by decide +kernel) rfl T1561,
    PublishedFull.of_table (stencil models[8]! 239) P1562 W1562 B1562
      (by decide +kernel) (by decide +kernel) rfl T1562,
    PublishedFull.of_table (stencil models[8]! 479) P1563 W1563 B1563
      (by decide +kernel) (by decide +kernel) rfl T1563,
    PublishedFull.of_table (stencil models[8]! 965) P1564 W1564 B1564
      (by decide +kernel) (by decide +kernel) rfl T1564,
    PublishedFull.of_table (stencil models[8]! 2423) P1565 W1565 B1565
      (by decide +kernel) (by decide +kernel) rfl T1565,
    PublishedFull.of_table (stencil models[8]! 6797) P1566 W1566 B1566
      (by decide +kernel) (by decide +kernel) rfl T1566,
    PublishedFull.of_table (stencil models[8]! 668) P1567 W1567 B1567
      (by decide +kernel) (by decide +kernel) rfl T1567,
    PublishedFull.of_table (stencil models[8]! 695) P1568 W1568 B1568
      (by decide +kernel) (by decide +kernel) rfl T1568,
    PublishedFull.of_table (stencil models[8]! 2855) P1569 W1569 B1569
      (by decide +kernel) (by decide +kernel) rfl T1569,
    PublishedFull.of_table (stencil models[8]! 7229) P1570 W1570 B1570
      (by decide +kernel) (by decide +kernel) rfl T1570,
    PublishedFull.of_table (stencil models[8]! 1667) P1571 W1571 B1571
      (by decide +kernel) (by decide +kernel) rfl T1571,
    PublishedFull.of_table (stencil models[8]! 4583) P1572 W1572 B1572
      (by decide +kernel) (by decide +kernel) rfl T1572,
    PublishedFull.of_table (stencil models[8]! 13331) P1573 W1573 B1573
      (by decide +kernel) (by decide +kernel) rfl T1573,
    PublishedFull.of_table (stencil models[8]! 707) P1574 W1574 B1574
      (by decide +kernel) (by decide +kernel) rfl T1574,
    PublishedFull.of_table (stencil models[8]! 713) P1575 W1575 B1575
      (by decide +kernel) (by decide +kernel) rfl T1575,
    PublishedFull.of_table (stencil models[8]! 2891) P1576 W1576 B1576
      (by decide +kernel) (by decide +kernel) rfl T1576,
    PublishedFull.of_table (stencil models[8]! 7265) P1577 W1577 B1577
      (by decide +kernel) (by decide +kernel) rfl T1577,
    PublishedFull.of_table (stencil models[8]! 1679) P1578 W1578 B1578
      (by decide +kernel) (by decide +kernel) rfl T1578,
    PublishedFull.of_table (stencil models[8]! 1685) P1579 W1579 B1579
      (by decide +kernel) (by decide +kernel) rfl T1579,
    PublishedFull.of_table (stencil models[8]! 3863) P1580 W1580 B1580
      (by decide +kernel) (by decide +kernel) rfl T1580,
    PublishedFull.of_table (stencil models[8]! 8237) P1581 W1581 B1581
      (by decide +kernel) (by decide +kernel) rfl T1581,
    PublishedFull.of_table (stencil models[8]! 4592) P1582 W1582 B1582
      (by decide +kernel) (by decide +kernel) rfl T1582,
    PublishedFull.of_table (stencil models[8]! 4595) P1583 W1583 B1583
      (by decide +kernel) (by decide +kernel) rfl T1583,
    PublishedFull.of_table (stencil models[8]! 4601) P1584 W1584 B1584
      (by decide +kernel) (by decide +kernel) rfl T1584,
    PublishedFull.of_table (stencil models[8]! 4835) P1585 W1585 B1585
      (by decide +kernel) (by decide +kernel) rfl T1585,
    PublishedFull.of_table (stencil models[8]! 5321) P1586 W1586 B1586
      (by decide +kernel) (by decide +kernel) rfl T1586,
    PublishedFull.of_table (stencil models[8]! 11153) P1587 W1587 B1587
      (by decide +kernel) (by decide +kernel) rfl T1587,
    PublishedFull.of_table (stencil models[8]! 13340) P1588 W1588 B1588
      (by decide +kernel) (by decide +kernel) rfl T1588,
    PublishedFull.of_table (stencil models[8]! 13343) P1589 W1589 B1589
      (by decide +kernel) (by decide +kernel) rfl T1589,
    PublishedFull.of_table (stencil models[8]! 13349) P1590 W1590 B1590
      (by decide +kernel) (by decide +kernel) rfl T1590,
    PublishedFull.of_table (stencil models[8]! 13583) P1591 W1591 B1591
      (by decide +kernel) (by decide +kernel) rfl T1591,
    PublishedFull.of_table (stencil models[8]! 14069) P1592 W1592 B1592
      (by decide +kernel) (by decide +kernel) rfl T1592,
    PublishedFull.of_table (stencil models[8]! 15527) P1593 W1593 B1593
      (by decide +kernel) (by decide +kernel) rfl T1593,
    PublishedFull.of_table (stencil models[8]! 2117) P1594 W1594 B1594
      (by decide +kernel) (by decide +kernel) rfl T1594,
    PublishedFull.of_table (stencil models[8]! 4295) P1595 W1595 B1595
      (by decide +kernel) (by decide +kernel) rfl T1595,
    PublishedFull.of_table (stencil models[8]! 8669) P1596 W1596 B1596
      (by decide +kernel) (by decide +kernel) rfl T1596,
    PublishedFull.of_table (stencil models[8]! 5024) P1597 W1597 B1597
      (by decide +kernel) (by decide +kernel) rfl T1597,
    PublishedFull.of_table (stencil models[8]! 5033) P1598 W1598 B1598
      (by decide +kernel) (by decide +kernel) rfl T1598,
    PublishedFull.of_table (stencil models[8]! 5051) P1599 W1599 B1599
      (by decide +kernel) (by decide +kernel) rfl T1599,
    PublishedFull.of_table (stencil models[8]! 5753) P1600 W1600 B1600
      (by decide +kernel) (by decide +kernel) rfl T1600,
    PublishedFull.of_table (stencil models[8]! 11585) P1601 W1601 B1601
      (by decide +kernel) (by decide +kernel) rfl T1601,
    PublishedFull.of_table (stencil models[8]! 13772) P1602 W1602 B1602
      (by decide +kernel) (by decide +kernel) rfl T1602,
    PublishedFull.of_table (stencil models[8]! 13781) P1603 W1603 B1603
      (by decide +kernel) (by decide +kernel) rfl T1603,
    PublishedFull.of_table (stencil models[8]! 13799) P1604 W1604 B1604
      (by decide +kernel) (by decide +kernel) rfl T1604,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page17
