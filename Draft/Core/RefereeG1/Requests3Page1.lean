module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_13
public import Draft.Parts.Tables.GateG1_14
public import Draft.Parts.Tables.GateG1_15
public import Draft.Parts.Tables.GateG1_16
public import Draft.Parts.Tables.GateG1_17

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page1

open GateSheet GateBits

def codes : List Nat := [2466, 32, 38, 110, 272, 758, 2216, 41, 95, 257, 743, 2201, 113, 275, 761, 2219, 815, 2273, 977, 2435, 2921, 119, 281, 767, 2225, 335, 821, 2279, 983, 2441, 353, 839, 2297, 1001, 2459, 2945, 1055, 2513, 2999, 3161]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 2466) P390 W390 B390
      (by decide +kernel) (by decide +kernel) rfl T390),
    Or.inl (PublishedFull.of_table (stencil models[3]! 32) P391 W391 B391
      (by decide +kernel) (by decide +kernel) rfl T391),
    Or.inl (PublishedFull.of_table (stencil models[3]! 38) P392 W392 B392
      (by decide +kernel) (by decide +kernel) rfl T392),
    Or.inl (PublishedFull.of_table (stencil models[3]! 110) P393 W393 B393
      (by decide +kernel) (by decide +kernel) rfl T393),
    Published.Row.of_plan (stencil models[3]! 272) P394 W394 B394 S394
      (by decide +kernel) (by decide +kernel) T394 plan394 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 758) P395 W395 B395
      (by decide +kernel) (by decide +kernel) rfl T395),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2216) P396 W396 B396
      (by decide +kernel) (by decide +kernel) rfl T396),
    Or.inl (PublishedFull.of_table (stencil models[3]! 41) P397 W397 B397
      (by decide +kernel) (by decide +kernel) rfl T397),
    Published.Row.of_plan (stencil models[3]! 95) P398 W398 B398 S398
      (by decide +kernel) (by decide +kernel) T398 plan398 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 257) P399 W399 B399
      (by decide +kernel) (by decide +kernel) rfl T399),
    Published.Row.of_plan (stencil models[3]! 743) P400 W400 B400 S400
      (by decide +kernel) (by decide +kernel) T400 plan400 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2201) P401 W401 B401
      (by decide +kernel) (by decide +kernel) rfl T401),
    Published.Row.of_plan (stencil models[3]! 113) P402 W402 B402 S402
      (by decide +kernel) (by decide +kernel) T402 plan402 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 275) P403 W403 B403 S403
      (by decide +kernel) (by decide +kernel) T403 plan403 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 761) P404 W404 B404
      (by decide +kernel) (by decide +kernel) rfl T404),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2219) P405 W405 B405
      (by decide +kernel) (by decide +kernel) rfl T405),
    Or.inl (PublishedFull.of_table (stencil models[3]! 815) P406 W406 B406
      (by decide +kernel) (by decide +kernel) rfl T406),
    Published.Row.of_plan (stencil models[3]! 2273) P407 W407 B407 S407
      (by decide +kernel) (by decide +kernel) T407 plan407 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 977) P408 W408 B408 S408
      (by decide +kernel) (by decide +kernel) T408 plan408 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2435) P409 W409 B409
      (by decide +kernel) (by decide +kernel) rfl T409),
    Published.Row.of_plan (stencil models[3]! 2921) P410 W410 B410 S410
      (by decide +kernel) (by decide +kernel) T410 plan410 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 119) P411 W411 B411
      (by decide +kernel) (by decide +kernel) rfl T411),
    Published.Row.of_plan (stencil models[3]! 281) P412 W412 B412 S412
      (by decide +kernel) (by decide +kernel) T412 plan412 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 767) P413 W413 B413
      (by decide +kernel) (by decide +kernel) rfl T413),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2225) P414 W414 B414
      (by decide +kernel) (by decide +kernel) rfl T414),
    Published.Row.of_plan (stencil models[3]! 335) P415 W415 B415 S415
      (by decide +kernel) (by decide +kernel) T415 plan415 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 821) P416 W416 B416
      (by decide +kernel) (by decide +kernel) rfl T416),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2279) P417 W417 B417
      (by decide +kernel) (by decide +kernel) rfl T417),
    Published.Row.of_plan (stencil models[3]! 983) P418 W418 B418 S418
      (by decide +kernel) (by decide +kernel) T418 plan418 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2441) P419 W419 B419 S419
      (by decide +kernel) (by decide +kernel) T419 plan419 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 353) P420 W420 B420 S420
      (by decide +kernel) (by decide +kernel) T420 plan420 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 839) P421 W421 B421 S421
      (by decide +kernel) (by decide +kernel) T421 plan421 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2297) P422 W422 B422
      (by decide +kernel) (by decide +kernel) rfl T422),
    Published.Row.of_plan (stencil models[3]! 1001) P423 W423 B423 S423
      (by decide +kernel) (by decide +kernel) T423 plan423 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2459) P424 W424 B424
      (by decide +kernel) (by decide +kernel) rfl T424),
    Published.Row.of_plan (stencil models[3]! 2945) P425 W425 B425 S425
      (by decide +kernel) (by decide +kernel) T425 plan425 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1055) P426 W426 B426 S426
      (by decide +kernel) (by decide +kernel) T426 plan426 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2513) P427 W427 B427 S427
      (by decide +kernel) (by decide +kernel) T427 plan427 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2999) P428 W428 B428 S428
      (by decide +kernel) (by decide +kernel) T428 plan428 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 3161) P429 W429 B429 S429
      (by decide +kernel) (by decide +kernel) T429 plan429 (by decide +kernel),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page1
