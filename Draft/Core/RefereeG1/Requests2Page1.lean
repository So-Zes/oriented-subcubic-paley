module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests2Page1

open GateSheet GateBits

def codes : List Nat := [25, 51, 105, 177, 183, 217, 26, 62, 74, 182, 218, 650, 1622, 78, 186, 222, 654, 1626, 666, 1638, 702, 1674]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[2]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[2]! 25) P328 W328 B328
      (by decide +kernel) (by decide +kernel) rfl T328),
    Or.inl (PublishedFull.of_table (stencil models[2]! 51) P329 W329 B329
      (by decide +kernel) (by decide +kernel) rfl T329),
    Or.inl (PublishedFull.of_table (stencil models[2]! 105) P330 W330 B330
      (by decide +kernel) (by decide +kernel) rfl T330),
    Or.inl (PublishedFull.of_table (stencil models[2]! 177) P331 W331 B331
      (by decide +kernel) (by decide +kernel) rfl T331),
    Or.inl (PublishedFull.of_table (stencil models[2]! 183) P332 W332 B332
      (by decide +kernel) (by decide +kernel) rfl T332),
    Or.inl (PublishedFull.of_table (stencil models[2]! 217) P333 W333 B333
      (by decide +kernel) (by decide +kernel) rfl T333),
    Or.inl (PublishedFull.of_table (stencil models[2]! 26) P334 W334 B334
      (by decide +kernel) (by decide +kernel) rfl T334),
    Or.inl (PublishedFull.of_table (stencil models[2]! 62) P335 W335 B335
      (by decide +kernel) (by decide +kernel) rfl T335),
    Or.inl (PublishedFull.of_table (stencil models[2]! 74) P336 W336 B336
      (by decide +kernel) (by decide +kernel) rfl T336),
    Or.inl (PublishedFull.of_table (stencil models[2]! 182) P337 W337 B337
      (by decide +kernel) (by decide +kernel) rfl T337),
    Or.inl (PublishedFull.of_table (stencil models[2]! 218) P338 W338 B338
      (by decide +kernel) (by decide +kernel) rfl T338),
    Or.inl (PublishedFull.of_table (stencil models[2]! 650) P339 W339 B339
      (by decide +kernel) (by decide +kernel) rfl T339),
    Or.inl (PublishedFull.of_table (stencil models[2]! 1622) P340 W340 B340
      (by decide +kernel) (by decide +kernel) rfl T340),
    Or.inl (PublishedFull.of_table (stencil models[2]! 78) P341 W341 B341
      (by decide +kernel) (by decide +kernel) rfl T341),
    Or.inl (PublishedFull.of_table (stencil models[2]! 186) P342 W342 B342
      (by decide +kernel) (by decide +kernel) rfl T342),
    Or.inl (PublishedFull.of_table (stencil models[2]! 222) P343 W343 B343
      (by decide +kernel) (by decide +kernel) rfl T343),
    Published.Row.of_plan (stencil models[2]! 654) P344 W344 B344 S344
      (by decide +kernel) (by decide +kernel) T344 plan344 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[2]! 1626) P345 W345 B345
      (by decide +kernel) (by decide +kernel) rfl T345),
    Or.inl (PublishedFull.of_table (stencil models[2]! 666) P346 W346 B346
      (by decide +kernel) (by decide +kernel) rfl T346),
    Published.Row.of_plan (stencil models[2]! 1638) P347 W347 B347 S347
      (by decide +kernel) (by decide +kernel) T347 plan347 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[2]! 702) P348 W348 B348
      (by decide +kernel) (by decide +kernel) rfl T348),
    Or.inl (PublishedFull.of_table (stencil models[2]! 1674) P349 W349 B349
      (by decide +kernel) (by decide +kernel) rfl T349),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests2Page1
