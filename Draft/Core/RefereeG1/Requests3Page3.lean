module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_21
public import Draft.Parts.Tables.GateG1_22
public import Draft.Parts.Tables.GateG1_23
public import Draft.Parts.Tables.GateG1_24
public import Draft.Parts.Tables.GateG1_25

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page3

open GateSheet GateBits

def codes : List Nat := [48, 102, 264, 750, 2208, 49, 103, 265, 751, 2209, 127, 289, 775, 2233, 343, 829, 2287, 991, 2449, 129, 291, 777, 2235, 345, 831, 2289, 993, 2451, 2937, 855, 2313, 1017, 2475, 2961, 1071, 2529, 3015, 3177, 58, 64]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 48) P470 W470 B470
      (by decide +kernel) (by decide +kernel) rfl T470),
    Published.Row.of_plan (stencil models[3]! 102) P471 W471 B471 S471
      (by decide +kernel) (by decide +kernel) T471 plan471 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 264) P472 W472 B472 S472
      (by decide +kernel) (by decide +kernel) T472 plan472 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 750) P473 W473 B473 S473
      (by decide +kernel) (by decide +kernel) T473 plan473 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2208) P474 W474 B474 S474
      (by decide +kernel) (by decide +kernel) T474 plan474 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 49) P475 W475 B475
      (by decide +kernel) (by decide +kernel) rfl T475),
    Published.Row.of_plan (stencil models[3]! 103) P476 W476 B476 S476
      (by decide +kernel) (by decide +kernel) T476 plan476 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 265) P477 W477 B477 S477
      (by decide +kernel) (by decide +kernel) T477 plan477 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 751) P478 W478 B478 S478
      (by decide +kernel) (by decide +kernel) T478 plan478 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2209) P479 W479 B479 S479
      (by decide +kernel) (by decide +kernel) T479 plan479 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 127) P480 W480 B480
      (by decide +kernel) (by decide +kernel) rfl T480),
    Or.inl (PublishedFull.of_table (stencil models[3]! 289) P481 W481 B481
      (by decide +kernel) (by decide +kernel) rfl T481),
    Or.inl (PublishedFull.of_table (stencil models[3]! 775) P482 W482 B482
      (by decide +kernel) (by decide +kernel) rfl T482),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2233) P483 W483 B483
      (by decide +kernel) (by decide +kernel) rfl T483),
    Published.Row.of_plan (stencil models[3]! 343) P484 W484 B484 S484
      (by decide +kernel) (by decide +kernel) T484 plan484 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 829) P485 W485 B485
      (by decide +kernel) (by decide +kernel) rfl T485),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2287) P486 W486 B486
      (by decide +kernel) (by decide +kernel) rfl T486),
    Published.Row.of_plan (stencil models[3]! 991) P487 W487 B487 S487
      (by decide +kernel) (by decide +kernel) T487 plan487 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2449) P488 W488 B488
      (by decide +kernel) (by decide +kernel) rfl T488),
    Published.Row.of_plan (stencil models[3]! 129) P489 W489 B489 S489
      (by decide +kernel) (by decide +kernel) T489 plan489 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 291) P490 W490 B490 S490
      (by decide +kernel) (by decide +kernel) T490 plan490 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 777) P491 W491 B491 S491
      (by decide +kernel) (by decide +kernel) T491 plan491 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2235) P492 W492 B492 S492
      (by decide +kernel) (by decide +kernel) T492 plan492 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 345) P493 W493 B493 S493
      (by decide +kernel) (by decide +kernel) T493 plan493 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 831) P494 W494 B494 S494
      (by decide +kernel) (by decide +kernel) T494 plan494 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2289) P495 W495 B495 S495
      (by decide +kernel) (by decide +kernel) T495 plan495 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 993) P496 W496 B496 S496
      (by decide +kernel) (by decide +kernel) T496 plan496 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2451) P497 W497 B497 S497
      (by decide +kernel) (by decide +kernel) T497 plan497 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2937) P498 W498 B498 S498
      (by decide +kernel) (by decide +kernel) T498 plan498 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 855) P499 W499 B499
      (by decide +kernel) (by decide +kernel) rfl T499),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2313) P500 W500 B500
      (by decide +kernel) (by decide +kernel) rfl T500),
    Published.Row.of_plan (stencil models[3]! 1017) P501 W501 B501 S501
      (by decide +kernel) (by decide +kernel) T501 plan501 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2475) P502 W502 B502
      (by decide +kernel) (by decide +kernel) rfl T502),
    Published.Row.of_plan (stencil models[3]! 2961) P503 W503 B503 S503
      (by decide +kernel) (by decide +kernel) T503 plan503 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1071) P504 W504 B504 S504
      (by decide +kernel) (by decide +kernel) T504 plan504 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2529) P505 W505 B505 S505
      (by decide +kernel) (by decide +kernel) T505 plan505 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3015) P506 W506 B506 S506
      (by decide +kernel) (by decide +kernel) T506 plan506 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3177) P507 W507 B507 S507
      (by decide +kernel) (by decide +kernel) T507 plan507 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 58) P508 W508 B508
      (by decide +kernel) (by decide +kernel) rfl T508),
    Or.inl (PublishedFull.of_table (stencil models[3]! 64) P509 W509 B509
      (by decide +kernel) (by decide +kernel) rfl T509),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page3
