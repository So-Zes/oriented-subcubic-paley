module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_92

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page0

open GateSheet GateBits

def codes : List Nat := [6673, 2461, 6835, 8779, 1057, 6889, 7375, 3163, 7537, 8995, 2305, 6679, 2467, 8785, 1063, 2521, 3007, 7381, 8839, 3169, 8857, 9019, 3241, 7615, 9073, 356, 2300, 6674, 2462, 6836, 8780, 1058, 2516, 6890, 3002, 7376, 8834, 3164, 7538, 8996]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 6673) P1671 W1671 B1671
      (by decide +kernel) (by decide +kernel) rfl T1671),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2461) P1672 W1672 B1672
      (by decide +kernel) (by decide +kernel) rfl T1672),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6835) P1673 W1673 B1673
      (by decide +kernel) (by decide +kernel) rfl T1673),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8779) P1674 W1674 B1674
      (by decide +kernel) (by decide +kernel) rfl T1674),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1057) P1675 W1675 B1675
      (by decide +kernel) (by decide +kernel) rfl T1675),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6889) P1676 W1676 B1676
      (by decide +kernel) (by decide +kernel) rfl T1676),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7375) P1677 W1677 B1677
      (by decide +kernel) (by decide +kernel) rfl T1677),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3163) P1678 W1678 B1678
      (by decide +kernel) (by decide +kernel) rfl T1678),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7537) P1679 W1679 B1679
      (by decide +kernel) (by decide +kernel) rfl T1679),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8995) P1680 W1680 B1680
      (by decide +kernel) (by decide +kernel) rfl T1680),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2305) P1681 W1681 B1681
      (by decide +kernel) (by decide +kernel) rfl T1681),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6679) P1682 W1682 B1682
      (by decide +kernel) (by decide +kernel) rfl T1682),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2467) P1683 W1683 B1683
      (by decide +kernel) (by decide +kernel) rfl T1683),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8785) P1684 W1684 B1684
      (by decide +kernel) (by decide +kernel) rfl T1684),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1063) P1685 W1685 B1685
      (by decide +kernel) (by decide +kernel) rfl T1685),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2521) P1686 W1686 B1686
      (by decide +kernel) (by decide +kernel) rfl T1686),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3007) P1687 W1687 B1687
      (by decide +kernel) (by decide +kernel) rfl T1687),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7381) P1688 W1688 B1688
      (by decide +kernel) (by decide +kernel) rfl T1688),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8839) P1689 W1689 B1689
      (by decide +kernel) (by decide +kernel) rfl T1689),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3169) P1690 W1690 B1690
      (by decide +kernel) (by decide +kernel) rfl T1690),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8857) P1691 W1691 B1691
      (by decide +kernel) (by decide +kernel) rfl T1691),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9019) P1692 W1692 B1692
      (by decide +kernel) (by decide +kernel) rfl T1692),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3241) P1693 W1693 B1693
      (by decide +kernel) (by decide +kernel) rfl T1693),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7615) P1694 W1694 B1694
      (by decide +kernel) (by decide +kernel) rfl T1694),
    Or.inl (PublishedFull.of_table (stencil models[9]! 9073) P1695 W1695 B1695
      (by decide +kernel) (by decide +kernel) rfl T1695),
    Or.inl (PublishedFull.of_table (stencil models[9]! 356) P1696 W1696 B1696
      (by decide +kernel) (by decide +kernel) rfl T1696),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2300) P1697 W1697 B1697
      (by decide +kernel) (by decide +kernel) rfl T1697),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6674) P1698 W1698 B1698
      (by decide +kernel) (by decide +kernel) rfl T1698),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2462) P1699 W1699 B1699
      (by decide +kernel) (by decide +kernel) rfl T1699),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6836) P1700 W1700 B1700
      (by decide +kernel) (by decide +kernel) rfl T1700),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8780) P1701 W1701 B1701
      (by decide +kernel) (by decide +kernel) rfl T1701),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1058) P1702 W1702 B1702
      (by decide +kernel) (by decide +kernel) rfl T1702),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2516) P1703 W1703 B1703
      (by decide +kernel) (by decide +kernel) rfl T1703),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6890) P1704 W1704 B1704
      (by decide +kernel) (by decide +kernel) rfl T1704),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3002) P1705 W1705 B1705
      (by decide +kernel) (by decide +kernel) rfl T1705),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7376) P1706 W1706 B1706
      (by decide +kernel) (by decide +kernel) rfl T1706),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8834) P1707 W1707 B1707
      (by decide +kernel) (by decide +kernel) rfl T1707),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3164) P1708 W1708 B1708
      (by decide +kernel) (by decide +kernel) rfl T1708),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7538) P1709 W1709 B1709
      (by decide +kernel) (by decide +kernel) rfl T1709),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8996) P1710 W1710 B1710
      (by decide +kernel) (by decide +kernel) rfl T1710),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page0
