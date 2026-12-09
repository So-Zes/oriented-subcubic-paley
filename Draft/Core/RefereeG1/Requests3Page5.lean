module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_29
public import Draft.Parts.Tables.GateG1_30
public import Draft.Parts.Tables.GateG1_31
public import Draft.Parts.Tables.GateG1_32
public import Draft.Parts.Tables.GateG1_33
public import Draft.Parts.Tables.GateG1_34
public import Draft.Parts.Tables.GateG1_35
public import Draft.Parts.Tables.GateG1_36
public import Draft.Parts.Tables.GateG1_37

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page5

open GateSheet GateBits

def codes : List Nat := [2353, 199, 901, 2359, 919, 2377, 3079, 201, 903, 2361, 921, 2379, 3081, 927, 2385, 3087, 3105, 499, 517, 1219, 2677, 523, 1225, 2683, 1243, 2701, 3403, 525, 1227, 2685, 1245, 2703, 3405, 1251, 2709, 3411, 3429, 1471, 1489, 1543]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 2353) P550 W550 B550
      (by decide +kernel) (by decide +kernel) rfl T550),
    Or.inl (PublishedFull.of_table (stencil models[3]! 199) P551 W551 B551
      (by decide +kernel) (by decide +kernel) rfl T551),
    Or.inl (PublishedFull.of_table (stencil models[3]! 901) P552 W552 B552
      (by decide +kernel) (by decide +kernel) rfl T552),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2359) P553 W553 B553
      (by decide +kernel) (by decide +kernel) rfl T553),
    Published.Row.of_plan (stencil models[3]! 919) P554 W554 B554 S554
      (by decide +kernel) (by decide +kernel) T554 plan554 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2377) P555 W555 B555 S555
      (by decide +kernel) (by decide +kernel) T555 plan555 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3079) P556 W556 B556 S556
      (by decide +kernel) (by decide +kernel) T556 plan556 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 201) P557 W557 B557 S557
      (by decide +kernel) (by decide +kernel) T557 plan557 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 903) P558 W558 B558
      (by decide +kernel) (by decide +kernel) rfl T558),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2361) P559 W559 B559
      (by decide +kernel) (by decide +kernel) rfl T559),
    Or.inl (PublishedFull.of_table (stencil models[3]! 921) P560 W560 B560
      (by decide +kernel) (by decide +kernel) rfl T560),
    Published.Row.of_plan (stencil models[3]! 2379) P561 W561 B561 S561
      (by decide +kernel) (by decide +kernel) T561 plan561 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3081) P562 W562 B562 S562
      (by decide +kernel) (by decide +kernel) T562 plan562 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 927) P563 W563 B563 S563
      (by decide +kernel) (by decide +kernel) T563 plan563 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2385) P564 W564 B564
      (by decide +kernel) (by decide +kernel) rfl T564),
    Published.Row.of_plan (stencil models[3]! 3087) P565 W565 B565 S565
      (by decide +kernel) (by decide +kernel) T565 plan565 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3105) P566 W566 B566 S566
      (by decide +kernel) (by decide +kernel) T566 plan566 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 499) P567 W567 B567 S567
      (by decide +kernel) (by decide +kernel) T567 plan567 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 517) P568 W568 B568 S568
      (by decide +kernel) (by decide +kernel) T568 plan568 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1219) P569 W569 B569 S569
      (by decide +kernel) (by decide +kernel) T569 plan569 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2677) P570 W570 B570
      (by decide +kernel) (by decide +kernel) rfl T570),
    Published.Row.of_plan (stencil models[3]! 523) P571 W571 B571 S571
      (by decide +kernel) (by decide +kernel) T571 plan571 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1225) P572 W572 B572 S572
      (by decide +kernel) (by decide +kernel) T572 plan572 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2683) P573 W573 B573
      (by decide +kernel) (by decide +kernel) rfl T573),
    Published.Row.of_plan (stencil models[3]! 1243) P574 W574 B574 S574
      (by decide +kernel) (by decide +kernel) T574 plan574 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2701) P575 W575 B575 S575
      (by decide +kernel) (by decide +kernel) T575 plan575 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3403) P576 W576 B576 S576
      (by decide +kernel) (by decide +kernel) T576 plan576 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 525) P577 W577 B577 S577
      (by decide +kernel) (by decide +kernel) T577 plan577 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1227) P578 W578 B578 S578
      (by decide +kernel) (by decide +kernel) T578 plan578 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2685) P579 W579 B579 S579
      (by decide +kernel) (by decide +kernel) T579 plan579 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1245) P580 W580 B580 S580
      (by decide +kernel) (by decide +kernel) T580 plan580 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2703) P581 W581 B581 S581
      (by decide +kernel) (by decide +kernel) T581 plan581 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 3405) P582 W582 B582
      (by decide +kernel) (by decide +kernel) rfl T582),
    Published.Row.of_plan (stencil models[3]! 1251) P583 W583 B583 S583
      (by decide +kernel) (by decide +kernel) T583 plan583 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2709) P584 W584 B584 S584
      (by decide +kernel) (by decide +kernel) T584 plan584 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3411) P585 W585 B585 S585
      (by decide +kernel) (by decide +kernel) T585 plan585 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3429) P586 W586 B586 S586
      (by decide +kernel) (by decide +kernel) T586 plan586 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1471) P587 W587 B587 S587
      (by decide +kernel) (by decide +kernel) T587 plan587 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1489) P588 W588 B588 S588
      (by decide +kernel) (by decide +kernel) T588 plan588 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1543) P589 W589 B589 S589
      (by decide +kernel) (by decide +kernel) T589 plan589 (by decide +kernel),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page5
