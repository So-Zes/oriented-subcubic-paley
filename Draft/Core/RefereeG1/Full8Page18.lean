module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_59
public import Draft.Parts.Tables.GateG1_60
public import Draft.Parts.Tables.GateG1_61
public import Draft.Parts.Tables.GateG1_62
public import Draft.Parts.Tables.GateG1_63
public import Draft.Parts.Tables.GateG1_64
public import Draft.Parts.Tables.GateG1_65
public import Draft.Parts.Tables.GateG1_66
public import Draft.Parts.Tables.GateG1_67
public import Draft.Parts.Tables.GateG1_68
public import Draft.Parts.Tables.GateG1_69
public import Draft.Parts.Tables.GateG1_70
public import Draft.Parts.Tables.GateG1_71
public import Draft.Parts.Tables.GateG1_72
public import Draft.Parts.Tables.GateG1_73
public import Draft.Parts.Tables.GateG1_74
public import Draft.Parts.Tables.GateG1_75
public import Draft.Parts.Tables.GateG1_76
public import Draft.Parts.Tables.GateG1_77
public import Draft.Parts.Tables.GateG1_78
public import Draft.Parts.Tables.GateG1_79

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page18

open GateSheet GateBits

def codes : List Nat := [14501, 15959, 5996, 6023, 6239, 12557, 14771, 14987, 17660, 17687, 17903, 18389, 240, 241, 672, 673, 1644, 1645, 13308, 13309, 709, 1680, 1681, 4597, 13344, 13345, 2112, 2113, 5029, 13776, 13777, 6001, 14749, 17665, 721, 1692, 1693, 4608, 4609, 13357, 2124, 2125, 5040, 5041]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 14501) P1605 W1605 B1605
      (by decide +kernel) (by decide +kernel) rfl T1605,
    PublishedFull.of_table (stencil models[8]! 15959) P1606 W1606 B1606
      (by decide +kernel) (by decide +kernel) rfl T1606,
    PublishedFull.of_table (stencil models[8]! 5996) P1607 W1607 B1607
      (by decide +kernel) (by decide +kernel) rfl T1607,
    PublishedFull.of_table (stencil models[8]! 6023) P1608 W1608 B1608
      (by decide +kernel) (by decide +kernel) rfl T1608,
    PublishedFull.of_table (stencil models[8]! 6239) P1609 W1609 B1609
      (by decide +kernel) (by decide +kernel) rfl T1609,
    PublishedFull.of_table (stencil models[8]! 12557) P1610 W1610 B1610
      (by decide +kernel) (by decide +kernel) rfl T1610,
    PublishedFull.of_table (stencil models[8]! 14771) P1611 W1611 B1611
      (by decide +kernel) (by decide +kernel) rfl T1611,
    PublishedFull.of_table (stencil models[8]! 14987) P1612 W1612 B1612
      (by decide +kernel) (by decide +kernel) rfl T1612,
    PublishedFull.of_table (stencil models[8]! 17660) P1613 W1613 B1613
      (by decide +kernel) (by decide +kernel) rfl T1613,
    PublishedFull.of_table (stencil models[8]! 17687) P1614 W1614 B1614
      (by decide +kernel) (by decide +kernel) rfl T1614,
    PublishedFull.of_table (stencil models[8]! 17903) P1615 W1615 B1615
      (by decide +kernel) (by decide +kernel) rfl T1615,
    PublishedFull.of_table (stencil models[8]! 18389) P1616 W1616 B1616
      (by decide +kernel) (by decide +kernel) rfl T1616,
    PublishedFull.of_table (stencil models[8]! 240) P1617 W1617 B1617
      (by decide +kernel) (by decide +kernel) rfl T1617,
    PublishedFull.of_table (stencil models[8]! 241) P1618 W1618 B1618
      (by decide +kernel) (by decide +kernel) rfl T1618,
    PublishedFull.of_table (stencil models[8]! 672) P1619 W1619 B1619
      (by decide +kernel) (by decide +kernel) rfl T1619,
    PublishedFull.of_table (stencil models[8]! 673) P1620 W1620 B1620
      (by decide +kernel) (by decide +kernel) rfl T1620,
    PublishedFull.of_table (stencil models[8]! 1644) P1621 W1621 B1621
      (by decide +kernel) (by decide +kernel) rfl T1621,
    PublishedFull.of_table (stencil models[8]! 1645) P1622 W1622 B1622
      (by decide +kernel) (by decide +kernel) rfl T1622,
    PublishedFull.of_table (stencil models[8]! 13308) P1623 W1623 B1623
      (by decide +kernel) (by decide +kernel) rfl T1623,
    PublishedFull.of_table (stencil models[8]! 13309) P1624 W1624 B1624
      (by decide +kernel) (by decide +kernel) rfl T1624,
    PublishedFull.of_table (stencil models[8]! 709) P1625 W1625 B1625
      (by decide +kernel) (by decide +kernel) rfl T1625,
    PublishedFull.of_table (stencil models[8]! 1680) P1626 W1626 B1626
      (by decide +kernel) (by decide +kernel) rfl T1626,
    PublishedFull.of_table (stencil models[8]! 1681) P1627 W1627 B1627
      (by decide +kernel) (by decide +kernel) rfl T1627,
    PublishedFull.of_table (stencil models[8]! 4597) P1628 W1628 B1628
      (by decide +kernel) (by decide +kernel) rfl T1628,
    PublishedFull.of_table (stencil models[8]! 13344) P1629 W1629 B1629
      (by decide +kernel) (by decide +kernel) rfl T1629,
    PublishedFull.of_table (stencil models[8]! 13345) P1630 W1630 B1630
      (by decide +kernel) (by decide +kernel) rfl T1630,
    PublishedFull.of_table (stencil models[8]! 2112) P1631 W1631 B1631
      (by decide +kernel) (by decide +kernel) rfl T1631,
    PublishedFull.of_table (stencil models[8]! 2113) P1632 W1632 B1632
      (by decide +kernel) (by decide +kernel) rfl T1632,
    PublishedFull.of_table (stencil models[8]! 5029) P1633 W1633 B1633
      (by decide +kernel) (by decide +kernel) rfl T1633,
    PublishedFull.of_table (stencil models[8]! 13776) P1634 W1634 B1634
      (by decide +kernel) (by decide +kernel) rfl T1634,
    PublishedFull.of_table (stencil models[8]! 13777) P1635 W1635 B1635
      (by decide +kernel) (by decide +kernel) rfl T1635,
    PublishedFull.of_table (stencil models[8]! 6001) P1636 W1636 B1636
      (by decide +kernel) (by decide +kernel) rfl T1636,
    PublishedFull.of_table (stencil models[8]! 14749) P1637 W1637 B1637
      (by decide +kernel) (by decide +kernel) rfl T1637,
    PublishedFull.of_table (stencil models[8]! 17665) P1638 W1638 B1638
      (by decide +kernel) (by decide +kernel) rfl T1638,
    PublishedFull.of_table (stencil models[8]! 721) P1639 W1639 B1639
      (by decide +kernel) (by decide +kernel) rfl T1639,
    PublishedFull.of_table (stencil models[8]! 1692) P1640 W1640 B1640
      (by decide +kernel) (by decide +kernel) rfl T1640,
    PublishedFull.of_table (stencil models[8]! 1693) P1641 W1641 B1641
      (by decide +kernel) (by decide +kernel) rfl T1641,
    PublishedFull.of_table (stencil models[8]! 4608) P1642 W1642 B1642
      (by decide +kernel) (by decide +kernel) rfl T1642,
    PublishedFull.of_table (stencil models[8]! 4609) P1643 W1643 B1643
      (by decide +kernel) (by decide +kernel) rfl T1643,
    PublishedFull.of_table (stencil models[8]! 13357) P1644 W1644 B1644
      (by decide +kernel) (by decide +kernel) rfl T1644,
    PublishedFull.of_table (stencil models[8]! 2124) P1645 W1645 B1645
      (by decide +kernel) (by decide +kernel) rfl T1645,
    PublishedFull.of_table (stencil models[8]! 2125) P1646 W1646 B1646
      (by decide +kernel) (by decide +kernel) rfl T1646,
    PublishedFull.of_table (stencil models[8]! 5040) P1647 W1647 B1647
      (by decide +kernel) (by decide +kernel) rfl T1647,
    PublishedFull.of_table (stencil models[8]! 5041) P1648 W1648 B1648
      (by decide +kernel) (by decide +kernel) rfl T1648,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page18
