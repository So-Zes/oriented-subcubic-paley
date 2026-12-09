module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests2Page0

open GateSheet GateBits

def codes : List Nat := [41, 113, 119, 353, 839, 43, 97, 123, 339, 825, 49, 103, 129, 345, 831, 67, 139, 145, 379, 865, 175, 193, 409, 895, 199, 415, 901, 433, 919, 201, 417, 903, 435, 921, 441, 927, 59, 65, 137, 191]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[2]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[2]! 41) P288 W288 B288
      (by decide +kernel) (by decide +kernel) rfl T288),
    Or.inl (PublishedFull.of_table (stencil models[2]! 113) P289 W289 B289
      (by decide +kernel) (by decide +kernel) rfl T289),
    Or.inl (PublishedFull.of_table (stencil models[2]! 119) P290 W290 B290
      (by decide +kernel) (by decide +kernel) rfl T290),
    Or.inl (PublishedFull.of_table (stencil models[2]! 353) P291 W291 B291
      (by decide +kernel) (by decide +kernel) rfl T291),
    Or.inl (PublishedFull.of_table (stencil models[2]! 839) P292 W292 B292
      (by decide +kernel) (by decide +kernel) rfl T292),
    Published.Row.of_plan (stencil models[2]! 43) P293 W293 B293 S293
      (by decide +kernel) (by decide +kernel) T293 plan293 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[2]! 97) P294 W294 B294
      (by decide +kernel) (by decide +kernel) rfl T294),
    Or.inl (PublishedFull.of_table (stencil models[2]! 123) P295 W295 B295
      (by decide +kernel) (by decide +kernel) rfl T295),
    Or.inl (PublishedFull.of_table (stencil models[2]! 339) P296 W296 B296
      (by decide +kernel) (by decide +kernel) rfl T296),
    Or.inl (PublishedFull.of_table (stencil models[2]! 825) P297 W297 B297
      (by decide +kernel) (by decide +kernel) rfl T297),
    Published.Row.of_plan (stencil models[2]! 49) P298 W298 B298 S298
      (by decide +kernel) (by decide +kernel) T298 plan298 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[2]! 103) P299 W299 B299
      (by decide +kernel) (by decide +kernel) rfl T299),
    Or.inl (PublishedFull.of_table (stencil models[2]! 129) P300 W300 B300
      (by decide +kernel) (by decide +kernel) rfl T300),
    Or.inl (PublishedFull.of_table (stencil models[2]! 345) P301 W301 B301
      (by decide +kernel) (by decide +kernel) rfl T301),
    Or.inl (PublishedFull.of_table (stencil models[2]! 831) P302 W302 B302
      (by decide +kernel) (by decide +kernel) rfl T302),
    Or.inl (PublishedFull.of_table (stencil models[2]! 67) P303 W303 B303
      (by decide +kernel) (by decide +kernel) rfl T303),
    Or.inl (PublishedFull.of_table (stencil models[2]! 139) P304 W304 B304
      (by decide +kernel) (by decide +kernel) rfl T304),
    Or.inl (PublishedFull.of_table (stencil models[2]! 145) P305 W305 B305
      (by decide +kernel) (by decide +kernel) rfl T305),
    Or.inl (PublishedFull.of_table (stencil models[2]! 379) P306 W306 B306
      (by decide +kernel) (by decide +kernel) rfl T306),
    Or.inl (PublishedFull.of_table (stencil models[2]! 865) P307 W307 B307
      (by decide +kernel) (by decide +kernel) rfl T307),
    Or.inl (PublishedFull.of_table (stencil models[2]! 175) P308 W308 B308
      (by decide +kernel) (by decide +kernel) rfl T308),
    Or.inl (PublishedFull.of_table (stencil models[2]! 193) P309 W309 B309
      (by decide +kernel) (by decide +kernel) rfl T309),
    Or.inl (PublishedFull.of_table (stencil models[2]! 409) P310 W310 B310
      (by decide +kernel) (by decide +kernel) rfl T310),
    Or.inl (PublishedFull.of_table (stencil models[2]! 895) P311 W311 B311
      (by decide +kernel) (by decide +kernel) rfl T311),
    Or.inl (PublishedFull.of_table (stencil models[2]! 199) P312 W312 B312
      (by decide +kernel) (by decide +kernel) rfl T312),
    Or.inl (PublishedFull.of_table (stencil models[2]! 415) P313 W313 B313
      (by decide +kernel) (by decide +kernel) rfl T313),
    Or.inl (PublishedFull.of_table (stencil models[2]! 901) P314 W314 B314
      (by decide +kernel) (by decide +kernel) rfl T314),
    Or.inl (PublishedFull.of_table (stencil models[2]! 433) P315 W315 B315
      (by decide +kernel) (by decide +kernel) rfl T315),
    Or.inl (PublishedFull.of_table (stencil models[2]! 919) P316 W316 B316
      (by decide +kernel) (by decide +kernel) rfl T316),
    Or.inl (PublishedFull.of_table (stencil models[2]! 201) P317 W317 B317
      (by decide +kernel) (by decide +kernel) rfl T317),
    Or.inl (PublishedFull.of_table (stencil models[2]! 417) P318 W318 B318
      (by decide +kernel) (by decide +kernel) rfl T318),
    Or.inl (PublishedFull.of_table (stencil models[2]! 903) P319 W319 B319
      (by decide +kernel) (by decide +kernel) rfl T319),
    Or.inl (PublishedFull.of_table (stencil models[2]! 435) P320 W320 B320
      (by decide +kernel) (by decide +kernel) rfl T320),
    Or.inl (PublishedFull.of_table (stencil models[2]! 921) P321 W321 B321
      (by decide +kernel) (by decide +kernel) rfl T321),
    Or.inl (PublishedFull.of_table (stencil models[2]! 441) P322 W322 B322
      (by decide +kernel) (by decide +kernel) rfl T322),
    Or.inl (PublishedFull.of_table (stencil models[2]! 927) P323 W323 B323
      (by decide +kernel) (by decide +kernel) rfl T323),
    Or.inl (PublishedFull.of_table (stencil models[2]! 59) P324 W324 B324
      (by decide +kernel) (by decide +kernel) rfl T324),
    Or.inl (PublishedFull.of_table (stencil models[2]! 65) P325 W325 B325
      (by decide +kernel) (by decide +kernel) rfl T325),
    Or.inl (PublishedFull.of_table (stencil models[2]! 137) P326 W326 B326
      (by decide +kernel) (by decide +kernel) rfl T326),
    Or.inl (PublishedFull.of_table (stencil models[2]! 191) P327 W327 B327
      (by decide +kernel) (by decide +kernel) rfl T327),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests2Page0
