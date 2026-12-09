module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_11
public import Draft.Parts.Tables.GateG1_12
public import Draft.Parts.Tables.GateG1_13

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page0

open GateSheet GateBits

def codes : List Nat := [40, 94, 256, 742, 2200, 112, 274, 760, 2218, 814, 2272, 976, 2434, 118, 280, 766, 2224, 820, 2278, 982, 2440, 838, 2296, 1000, 2458, 120, 282, 768, 2226, 822, 2280, 984, 2442, 840, 2298, 1002, 2460, 846, 2304, 1008]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 40) P350 W350 B350
      (by decide +kernel) (by decide +kernel) rfl T350),
    Or.inl (PublishedFull.of_table (stencil models[3]! 94) P351 W351 B351
      (by decide +kernel) (by decide +kernel) rfl T351),
    Or.inl (PublishedFull.of_table (stencil models[3]! 256) P352 W352 B352
      (by decide +kernel) (by decide +kernel) rfl T352),
    Published.Row.of_plan (stencil models[3]! 742) P353 W353 B353 S353
      (by decide +kernel) (by decide +kernel) T353 plan353 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2200) P354 W354 B354
      (by decide +kernel) (by decide +kernel) rfl T354),
    Published.Row.of_plan (stencil models[3]! 112) P355 W355 B355 S355
      (by decide +kernel) (by decide +kernel) T355 plan355 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 274) P356 W356 B356 S356
      (by decide +kernel) (by decide +kernel) T356 plan356 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 760) P357 W357 B357 S357
      (by decide +kernel) (by decide +kernel) T357 plan357 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 2218) P358 W358 B358 S358
      (by decide +kernel) (by decide +kernel) T358 plan358 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 814) P359 W359 B359
      (by decide +kernel) (by decide +kernel) rfl T359),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2272) P360 W360 B360
      (by decide +kernel) (by decide +kernel) rfl T360),
    Or.inl (PublishedFull.of_table (stencil models[3]! 976) P361 W361 B361
      (by decide +kernel) (by decide +kernel) rfl T361),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2434) P362 W362 B362
      (by decide +kernel) (by decide +kernel) rfl T362),
    Or.inl (PublishedFull.of_table (stencil models[3]! 118) P363 W363 B363
      (by decide +kernel) (by decide +kernel) rfl T363),
    Or.inl (PublishedFull.of_table (stencil models[3]! 280) P364 W364 B364
      (by decide +kernel) (by decide +kernel) rfl T364),
    Or.inl (PublishedFull.of_table (stencil models[3]! 766) P365 W365 B365
      (by decide +kernel) (by decide +kernel) rfl T365),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2224) P366 W366 B366
      (by decide +kernel) (by decide +kernel) rfl T366),
    Or.inl (PublishedFull.of_table (stencil models[3]! 820) P367 W367 B367
      (by decide +kernel) (by decide +kernel) rfl T367),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2278) P368 W368 B368
      (by decide +kernel) (by decide +kernel) rfl T368),
    Or.inl (PublishedFull.of_table (stencil models[3]! 982) P369 W369 B369
      (by decide +kernel) (by decide +kernel) rfl T369),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2440) P370 W370 B370
      (by decide +kernel) (by decide +kernel) rfl T370),
    Or.inl (PublishedFull.of_table (stencil models[3]! 838) P371 W371 B371
      (by decide +kernel) (by decide +kernel) rfl T371),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2296) P372 W372 B372
      (by decide +kernel) (by decide +kernel) rfl T372),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1000) P373 W373 B373
      (by decide +kernel) (by decide +kernel) rfl T373),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2458) P374 W374 B374
      (by decide +kernel) (by decide +kernel) rfl T374),
    Or.inl (PublishedFull.of_table (stencil models[3]! 120) P375 W375 B375
      (by decide +kernel) (by decide +kernel) rfl T375),
    Published.Row.of_plan (stencil models[3]! 282) P376 W376 B376 S376
      (by decide +kernel) (by decide +kernel) T376 plan376 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 768) P377 W377 B377
      (by decide +kernel) (by decide +kernel) rfl T377),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2226) P378 W378 B378
      (by decide +kernel) (by decide +kernel) rfl T378),
    Or.inl (PublishedFull.of_table (stencil models[3]! 822) P379 W379 B379
      (by decide +kernel) (by decide +kernel) rfl T379),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2280) P380 W380 B380
      (by decide +kernel) (by decide +kernel) rfl T380),
    Or.inl (PublishedFull.of_table (stencil models[3]! 984) P381 W381 B381
      (by decide +kernel) (by decide +kernel) rfl T381),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2442) P382 W382 B382
      (by decide +kernel) (by decide +kernel) rfl T382),
    Or.inl (PublishedFull.of_table (stencil models[3]! 840) P383 W383 B383
      (by decide +kernel) (by decide +kernel) rfl T383),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2298) P384 W384 B384
      (by decide +kernel) (by decide +kernel) rfl T384),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1002) P385 W385 B385
      (by decide +kernel) (by decide +kernel) rfl T385),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2460) P386 W386 B386
      (by decide +kernel) (by decide +kernel) rfl T386),
    Or.inl (PublishedFull.of_table (stencil models[3]! 846) P387 W387 B387
      (by decide +kernel) (by decide +kernel) rfl T387),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2304) P388 W388 B388
      (by decide +kernel) (by decide +kernel) rfl T388),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1008) P389 W389 B389
      (by decide +kernel) (by decide +kernel) rfl T389),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page0
