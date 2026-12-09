module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_37
public import Draft.Parts.Tables.GateG1_38
public import Draft.Parts.Tables.GateG1_39
public import Draft.Parts.Tables.GateG1_40

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page6

open GateSheet GateBits

def codes : List Nat := [1705, 1495, 1549, 1711, 1567, 1729, 1783, 1497, 1551, 1713, 1569, 1731, 1785, 1575, 1737, 1791, 1809, 4387, 4405, 4459, 4621, 4411, 4465, 4627, 4483, 4645, 4699, 4413, 4467, 4629, 4485, 4647, 4701, 4491, 4653, 4707, 4725, 17, 35, 737]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Published.Row.of_plan (stencil models[3]! 1705) P590 W590 B590 S590
      (by decide +kernel) (by decide +kernel) T590 plan590 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1495) P591 W591 B591 S591
      (by decide +kernel) (by decide +kernel) T591 plan591 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1549) P592 W592 B592 S592
      (by decide +kernel) (by decide +kernel) T592 plan592 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1711) P593 W593 B593 S593
      (by decide +kernel) (by decide +kernel) T593 plan593 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1567) P594 W594 B594 S594
      (by decide +kernel) (by decide +kernel) T594 plan594 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1729) P595 W595 B595 S595
      (by decide +kernel) (by decide +kernel) T595 plan595 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1783) P596 W596 B596 S596
      (by decide +kernel) (by decide +kernel) T596 plan596 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1497) P597 W597 B597 S597
      (by decide +kernel) (by decide +kernel) T597 plan597 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1551) P598 W598 B598 S598
      (by decide +kernel) (by decide +kernel) T598 plan598 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1713) P599 W599 B599 S599
      (by decide +kernel) (by decide +kernel) T599 plan599 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1569) P600 W600 B600
      (by decide +kernel) (by decide +kernel) rfl T600),
    Published.Row.of_plan (stencil models[3]! 1731) P601 W601 B601 S601
      (by decide +kernel) (by decide +kernel) T601 plan601 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1785) P602 W602 B602
      (by decide +kernel) (by decide +kernel) rfl T602),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1575) P603 W603 B603
      (by decide +kernel) (by decide +kernel) rfl T603),
    Published.Row.of_plan (stencil models[3]! 1737) P604 W604 B604 S604
      (by decide +kernel) (by decide +kernel) T604 plan604 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1791) P605 W605 B605 S605
      (by decide +kernel) (by decide +kernel) T605 plan605 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1809) P606 W606 B606 S606
      (by decide +kernel) (by decide +kernel) T606 plan606 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4387) P607 W607 B607 S607
      (by decide +kernel) (by decide +kernel) T607 plan607 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4405) P608 W608 B608 S608
      (by decide +kernel) (by decide +kernel) T608 plan608 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4459) P609 W609 B609 S609
      (by decide +kernel) (by decide +kernel) T609 plan609 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4621) P610 W610 B610
      (by decide +kernel) (by decide +kernel) rfl T610),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4411) P611 W611 B611
      (by decide +kernel) (by decide +kernel) rfl T611),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4465) P612 W612 B612
      (by decide +kernel) (by decide +kernel) rfl T612),
    Published.Row.of_plan (stencil models[3]! 4627) P613 W613 B613 S613
      (by decide +kernel) (by decide +kernel) T613 plan613 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4483) P614 W614 B614 S614
      (by decide +kernel) (by decide +kernel) T614 plan614 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4645) P615 W615 B615 S615
      (by decide +kernel) (by decide +kernel) T615 plan615 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4699) P616 W616 B616 S616
      (by decide +kernel) (by decide +kernel) T616 plan616 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4413) P617 W617 B617 S617
      (by decide +kernel) (by decide +kernel) T617 plan617 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4467) P618 W618 B618
      (by decide +kernel) (by decide +kernel) rfl T618),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4629) P619 W619 B619
      (by decide +kernel) (by decide +kernel) rfl T619),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4485) P620 W620 B620
      (by decide +kernel) (by decide +kernel) rfl T620),
    Published.Row.of_plan (stencil models[3]! 4647) P621 W621 B621 S621
      (by decide +kernel) (by decide +kernel) T621 plan621 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4701) P622 W622 B622 S622
      (by decide +kernel) (by decide +kernel) T622 plan622 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4491) P623 W623 B623
      (by decide +kernel) (by decide +kernel) rfl T623),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4653) P624 W624 B624
      (by decide +kernel) (by decide +kernel) rfl T624),
    Published.Row.of_plan (stencil models[3]! 4707) P625 W625 B625 S625
      (by decide +kernel) (by decide +kernel) T625 plan625 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4725) P626 W626 B626 S626
      (by decide +kernel) (by decide +kernel) T626 plan626 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 17) P627 W627 B627
      (by decide +kernel) (by decide +kernel) rfl T627),
    Or.inl (PublishedFull.of_table (stencil models[3]! 35) P628 W628 B628
      (by decide +kernel) (by decide +kernel) rfl T628),
    Or.inl (PublishedFull.of_table (stencil models[3]! 737) P629 W629 B629
      (by decide +kernel) (by decide +kernel) rfl T629),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page6
