module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_17
public import Draft.Parts.Tables.GateG1_18
public import Draft.Parts.Tables.GateG1_19
public import Draft.Parts.Tables.GateG1_20
public import Draft.Parts.Tables.GateG1_21

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page2

open GateSheet GateBits

def codes : List Nat := [16, 42, 96, 258, 744, 2202, 43, 97, 259, 745, 2203, 115, 277, 763, 2221, 817, 2275, 979, 2437, 2923, 123, 285, 771, 2229, 339, 825, 2283, 987, 2445, 2931, 357, 843, 2301, 1005, 2463, 1059, 2517, 3003, 3165, 22]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 16) P430 W430 B430
      (by decide +kernel) (by decide +kernel) rfl T430),
    Or.inl (PublishedFull.of_table (stencil models[3]! 42) P431 W431 B431
      (by decide +kernel) (by decide +kernel) rfl T431),
    Or.inl (PublishedFull.of_table (stencil models[3]! 96) P432 W432 B432
      (by decide +kernel) (by decide +kernel) rfl T432),
    Or.inl (PublishedFull.of_table (stencil models[3]! 258) P433 W433 B433
      (by decide +kernel) (by decide +kernel) rfl T433),
    Or.inl (PublishedFull.of_table (stencil models[3]! 744) P434 W434 B434
      (by decide +kernel) (by decide +kernel) rfl T434),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2202) P435 W435 B435
      (by decide +kernel) (by decide +kernel) rfl T435),
    Or.inl (PublishedFull.of_table (stencil models[3]! 43) P436 W436 B436
      (by decide +kernel) (by decide +kernel) rfl T436),
    Or.inl (PublishedFull.of_table (stencil models[3]! 97) P437 W437 B437
      (by decide +kernel) (by decide +kernel) rfl T437),
    Or.inl (PublishedFull.of_table (stencil models[3]! 259) P438 W438 B438
      (by decide +kernel) (by decide +kernel) rfl T438),
    Or.inl (PublishedFull.of_table (stencil models[3]! 745) P439 W439 B439
      (by decide +kernel) (by decide +kernel) rfl T439),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2203) P440 W440 B440
      (by decide +kernel) (by decide +kernel) rfl T440),
    Published.Row.of_plan (stencil models[3]! 115) P441 W441 B441 S441
      (by decide +kernel) (by decide +kernel) T441 plan441 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 277) P442 W442 B442 S442
      (by decide +kernel) (by decide +kernel) T442 plan442 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 763) P443 W443 B443 S443
      (by decide +kernel) (by decide +kernel) T443 plan443 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2221) P444 W444 B444 S444
      (by decide +kernel) (by decide +kernel) T444 plan444 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 817) P445 W445 B445
      (by decide +kernel) (by decide +kernel) rfl T445),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2275) P446 W446 B446
      (by decide +kernel) (by decide +kernel) rfl T446),
    Or.inl (PublishedFull.of_table (stencil models[3]! 979) P447 W447 B447
      (by decide +kernel) (by decide +kernel) rfl T447),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2437) P448 W448 B448
      (by decide +kernel) (by decide +kernel) rfl T448),
    Published.Row.of_plan (stencil models[3]! 2923) P449 W449 B449 S449
      (by decide +kernel) (by decide +kernel) T449 plan449 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 123) P450 W450 B450
      (by decide +kernel) (by decide +kernel) rfl T450),
    Or.inl (PublishedFull.of_table (stencil models[3]! 285) P451 W451 B451
      (by decide +kernel) (by decide +kernel) rfl T451),
    Or.inl (PublishedFull.of_table (stencil models[3]! 771) P452 W452 B452
      (by decide +kernel) (by decide +kernel) rfl T452),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2229) P453 W453 B453
      (by decide +kernel) (by decide +kernel) rfl T453),
    Published.Row.of_plan (stencil models[3]! 339) P454 W454 B454 S454
      (by decide +kernel) (by decide +kernel) T454 plan454 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 825) P455 W455 B455
      (by decide +kernel) (by decide +kernel) rfl T455),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2283) P456 W456 B456
      (by decide +kernel) (by decide +kernel) rfl T456),
    Or.inl (PublishedFull.of_table (stencil models[3]! 987) P457 W457 B457
      (by decide +kernel) (by decide +kernel) rfl T457),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2445) P458 W458 B458
      (by decide +kernel) (by decide +kernel) rfl T458),
    Published.Row.of_plan (stencil models[3]! 2931) P459 W459 B459 S459
      (by decide +kernel) (by decide +kernel) T459 plan459 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 357) P460 W460 B460 S460
      (by decide +kernel) (by decide +kernel) T460 plan460 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 843) P461 W461 B461
      (by decide +kernel) (by decide +kernel) rfl T461),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2301) P462 W462 B462
      (by decide +kernel) (by decide +kernel) rfl T462),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1005) P463 W463 B463
      (by decide +kernel) (by decide +kernel) rfl T463),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2463) P464 W464 B464
      (by decide +kernel) (by decide +kernel) rfl T464),
    Published.Row.of_plan (stencil models[3]! 1059) P465 W465 B465 S465
      (by decide +kernel) (by decide +kernel) T465 plan465 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2517) P466 W466 B466 S466
      (by decide +kernel) (by decide +kernel) T466 plan466 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3003) P467 W467 B467 S467
      (by decide +kernel) (by decide +kernel) T467 plan467 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3165) P468 W468 B468 S468
      (by decide +kernel) (by decide +kernel) T468 plan468 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 22) P469 W469 B469
      (by decide +kernel) (by decide +kernel) rfl T469),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page2
