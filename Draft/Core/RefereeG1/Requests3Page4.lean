module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_25
public import Draft.Parts.Tables.GateG1_26
public import Draft.Parts.Tables.GateG1_27
public import Draft.Parts.Tables.GateG1_28
public import Draft.Parts.Tables.GateG1_29

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page4

open GateSheet GateBits

def codes : List Nat := [136, 298, 784, 2242, 67, 139, 301, 787, 2245, 145, 307, 793, 2251, 379, 865, 2323, 1027, 2485, 2971, 147, 309, 795, 2253, 381, 867, 2325, 1029, 2487, 873, 2331, 1035, 2493, 2979, 1107, 2565, 3051, 3213, 175, 193, 895]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 136) P510 W510 B510
      (by decide +kernel) (by decide +kernel) rfl T510),
    Or.inl (PublishedFull.of_table (stencil models[3]! 298) P511 W511 B511
      (by decide +kernel) (by decide +kernel) rfl T511),
    Published.Row.of_plan (stencil models[3]! 784) P512 W512 B512 S512
      (by decide +kernel) (by decide +kernel) T512 plan512 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2242) P513 W513 B513
      (by decide +kernel) (by decide +kernel) rfl T513),
    Or.inl (PublishedFull.of_table (stencil models[3]! 67) P514 W514 B514
      (by decide +kernel) (by decide +kernel) rfl T514),
    Or.inl (PublishedFull.of_table (stencil models[3]! 139) P515 W515 B515
      (by decide +kernel) (by decide +kernel) rfl T515),
    Or.inl (PublishedFull.of_table (stencil models[3]! 301) P516 W516 B516
      (by decide +kernel) (by decide +kernel) rfl T516),
    Published.Row.of_plan (stencil models[3]! 787) P517 W517 B517 S517
      (by decide +kernel) (by decide +kernel) T517 plan517 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2245) P518 W518 B518 S518
      (by decide +kernel) (by decide +kernel) T518 plan518 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 145) P519 W519 B519
      (by decide +kernel) (by decide +kernel) rfl T519),
    Or.inl (PublishedFull.of_table (stencil models[3]! 307) P520 W520 B520
      (by decide +kernel) (by decide +kernel) rfl T520),
    Published.Row.of_plan (stencil models[3]! 793) P521 W521 B521 S521
      (by decide +kernel) (by decide +kernel) T521 plan521 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2251) P522 W522 B522
      (by decide +kernel) (by decide +kernel) rfl T522),
    Published.Row.of_plan (stencil models[3]! 379) P523 W523 B523 S523
      (by decide +kernel) (by decide +kernel) T523 plan523 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 865) P524 W524 B524
      (by decide +kernel) (by decide +kernel) rfl T524),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2323) P525 W525 B525
      (by decide +kernel) (by decide +kernel) rfl T525),
    Published.Row.of_plan (stencil models[3]! 1027) P526 W526 B526 S526
      (by decide +kernel) (by decide +kernel) T526 plan526 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2485) P527 W527 B527 S527
      (by decide +kernel) (by decide +kernel) T527 plan527 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2971) P528 W528 B528 S528
      (by decide +kernel) (by decide +kernel) T528 plan528 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 147) P529 W529 B529
      (by decide +kernel) (by decide +kernel) rfl T529),
    Published.Row.of_plan (stencil models[3]! 309) P530 W530 B530 S530
      (by decide +kernel) (by decide +kernel) T530 plan530 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 795) P531 W531 B531
      (by decide +kernel) (by decide +kernel) rfl T531),
    Published.Row.of_plan (stencil models[3]! 2253) P532 W532 B532 S532
      (by decide +kernel) (by decide +kernel) T532 plan532 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 381) P533 W533 B533 S533
      (by decide +kernel) (by decide +kernel) T533 plan533 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 867) P534 W534 B534
      (by decide +kernel) (by decide +kernel) rfl T534),
    Published.Row.of_plan (stencil models[3]! 2325) P535 W535 B535 S535
      (by decide +kernel) (by decide +kernel) T535 plan535 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1029) P536 W536 B536 S536
      (by decide +kernel) (by decide +kernel) T536 plan536 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2487) P537 W537 B537
      (by decide +kernel) (by decide +kernel) rfl T537),
    Published.Row.of_plan (stencil models[3]! 873) P538 W538 B538 S538
      (by decide +kernel) (by decide +kernel) T538 plan538 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2331) P539 W539 B539
      (by decide +kernel) (by decide +kernel) rfl T539),
    Published.Row.of_plan (stencil models[3]! 1035) P540 W540 B540 S540
      (by decide +kernel) (by decide +kernel) T540 plan540 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2493) P541 W541 B541
      (by decide +kernel) (by decide +kernel) rfl T541),
    Published.Row.of_plan (stencil models[3]! 2979) P542 W542 B542 S542
      (by decide +kernel) (by decide +kernel) T542 plan542 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1107) P543 W543 B543 S543
      (by decide +kernel) (by decide +kernel) T543 plan543 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2565) P544 W544 B544 S544
      (by decide +kernel) (by decide +kernel) T544 plan544 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3051) P545 W545 B545 S545
      (by decide +kernel) (by decide +kernel) T545 plan545 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3213) P546 W546 B546 S546
      (by decide +kernel) (by decide +kernel) T546 plan546 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 175) P547 W547 B547 S547
      (by decide +kernel) (by decide +kernel) T547 plan547 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 193) P548 W548 B548 S548
      (by decide +kernel) (by decide +kernel) T548 plan548 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 895) P549 W549 B549 S549
      (by decide +kernel) (by decide +kernel) T549 plan549 (by decide +kernel),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page4
