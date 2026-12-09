module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_10
public import Draft.Parts.Tables.GateG1_11

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests1Page3

open GateSheet GateBits

def codes : List Nat := [1554, 154, 156, 396, 882, 183, 588, 612, 1560, 1584, 217, 622, 630, 1594, 1602, 26, 107, 62, 143, 575, 1547, 74, 155, 182, 218, 623, 1595, 650, 1622, 78, 159, 186, 591, 1563, 222, 654, 1626, 639, 1611, 666]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[1]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[1]! 1554) P245 W245 B245
      (by decide +kernel) (by decide +kernel) rfl T245),
    Or.inl (PublishedFull.of_table (stencil models[1]! 154) P246 W246 B246
      (by decide +kernel) (by decide +kernel) rfl T246),
    Or.inl (PublishedFull.of_table (stencil models[1]! 156) P247 W247 B247
      (by decide +kernel) (by decide +kernel) rfl T247),
    Or.inl (PublishedFull.of_table (stencil models[1]! 396) P248 W248 B248
      (by decide +kernel) (by decide +kernel) rfl T248),
    Or.inl (PublishedFull.of_table (stencil models[1]! 882) P249 W249 B249
      (by decide +kernel) (by decide +kernel) rfl T249),
    Or.inl (PublishedFull.of_table (stencil models[1]! 183) P250 W250 B250
      (by decide +kernel) (by decide +kernel) rfl T250),
    Published.Row.of_plan (stencil models[1]! 588) P251 W251 B251 S251
      (by decide +kernel) (by decide +kernel) T251 plan251 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 612) P252 W252 B252 S252
      (by decide +kernel) (by decide +kernel) T252 plan252 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1560) P253 W253 B253
      (by decide +kernel) (by decide +kernel) rfl T253),
    Published.Row.of_plan (stencil models[1]! 1584) P254 W254 B254 S254
      (by decide +kernel) (by decide +kernel) T254 plan254 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 217) P255 W255 B255
      (by decide +kernel) (by decide +kernel) rfl T255),
    Or.inl (PublishedFull.of_table (stencil models[1]! 622) P256 W256 B256
      (by decide +kernel) (by decide +kernel) rfl T256),
    Published.Row.of_plan (stencil models[1]! 630) P257 W257 B257 S257
      (by decide +kernel) (by decide +kernel) T257 plan257 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1594) P258 W258 B258
      (by decide +kernel) (by decide +kernel) rfl T258),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1602) P259 W259 B259
      (by decide +kernel) (by decide +kernel) rfl T259),
    Or.inl (PublishedFull.of_table (stencil models[1]! 26) P260 W260 B260
      (by decide +kernel) (by decide +kernel) rfl T260),
    Or.inl (PublishedFull.of_table (stencil models[1]! 107) P261 W261 B261
      (by decide +kernel) (by decide +kernel) rfl T261),
    Or.inl (PublishedFull.of_table (stencil models[1]! 62) P262 W262 B262
      (by decide +kernel) (by decide +kernel) rfl T262),
    Or.inl (PublishedFull.of_table (stencil models[1]! 143) P263 W263 B263
      (by decide +kernel) (by decide +kernel) rfl T263),
    Published.Row.of_plan (stencil models[1]! 575) P264 W264 B264 S264
      (by decide +kernel) (by decide +kernel) T264 plan264 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1547) P265 W265 B265
      (by decide +kernel) (by decide +kernel) rfl T265),
    Or.inl (PublishedFull.of_table (stencil models[1]! 74) P266 W266 B266
      (by decide +kernel) (by decide +kernel) rfl T266),
    Or.inl (PublishedFull.of_table (stencil models[1]! 155) P267 W267 B267
      (by decide +kernel) (by decide +kernel) rfl T267),
    Or.inl (PublishedFull.of_table (stencil models[1]! 182) P268 W268 B268
      (by decide +kernel) (by decide +kernel) rfl T268),
    Or.inl (PublishedFull.of_table (stencil models[1]! 218) P269 W269 B269
      (by decide +kernel) (by decide +kernel) rfl T269),
    Published.Row.of_plan (stencil models[1]! 623) P270 W270 B270 S270
      (by decide +kernel) (by decide +kernel) T270 plan270 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1595) P271 W271 B271
      (by decide +kernel) (by decide +kernel) rfl T271),
    Or.inl (PublishedFull.of_table (stencil models[1]! 650) P272 W272 B272
      (by decide +kernel) (by decide +kernel) rfl T272),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1622) P273 W273 B273
      (by decide +kernel) (by decide +kernel) rfl T273),
    Or.inl (PublishedFull.of_table (stencil models[1]! 78) P274 W274 B274
      (by decide +kernel) (by decide +kernel) rfl T274),
    Or.inl (PublishedFull.of_table (stencil models[1]! 159) P275 W275 B275
      (by decide +kernel) (by decide +kernel) rfl T275),
    Or.inl (PublishedFull.of_table (stencil models[1]! 186) P276 W276 B276
      (by decide +kernel) (by decide +kernel) rfl T276),
    Published.Row.of_plan (stencil models[1]! 591) P277 W277 B277 S277
      (by decide +kernel) (by decide +kernel) T277 plan277 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1563) P278 W278 B278 S278
      (by decide +kernel) (by decide +kernel) T278 plan278 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 222) P279 W279 B279
      (by decide +kernel) (by decide +kernel) rfl T279),
    Or.inl (PublishedFull.of_table (stencil models[1]! 654) P280 W280 B280
      (by decide +kernel) (by decide +kernel) rfl T280),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1626) P281 W281 B281
      (by decide +kernel) (by decide +kernel) rfl T281),
    Published.Row.of_plan (stencil models[1]! 639) P282 W282 B282 S282
      (by decide +kernel) (by decide +kernel) T282 plan282 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1611) P283 W283 B283 S283
      (by decide +kernel) (by decide +kernel) T283 plan283 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 666) P284 W284 B284
      (by decide +kernel) (by decide +kernel) rfl T284),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests1Page3
