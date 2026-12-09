module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_09
public import Draft.Parts.Tables.GateG1_10

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests1Page2

open GateSheet GateBits

def codes : List Nat := [927, 580, 598, 604, 606, 1552, 1570, 1576, 1578, 98, 116, 332, 818, 104, 128, 137, 59, 140, 65, 146, 380, 866, 191, 572, 596, 1544, 1568, 105, 25, 106, 51, 132, 348, 834, 142, 150, 177, 574, 582, 1546]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[1]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[1]! 927) P205 W205 B205
      (by decide +kernel) (by decide +kernel) rfl T205),
    Published.Row.of_plan (stencil models[1]! 580) P206 W206 B206 S206
      (by decide +kernel) (by decide +kernel) T206 plan206 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 598) P207 W207 B207 S207
      (by decide +kernel) (by decide +kernel) T207 plan207 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 604) P208 W208 B208 S208
      (by decide +kernel) (by decide +kernel) T208 plan208 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 606) P209 W209 B209 S209
      (by decide +kernel) (by decide +kernel) T209 plan209 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1552) P210 W210 B210
      (by decide +kernel) (by decide +kernel) rfl T210),
    Published.Row.of_plan (stencil models[1]! 1570) P211 W211 B211 S211
      (by decide +kernel) (by decide +kernel) T211 plan211 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1576) P212 W212 B212 S212
      (by decide +kernel) (by decide +kernel) T212 plan212 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1578) P213 W213 B213 S213
      (by decide +kernel) (by decide +kernel) T213 plan213 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 98) P214 W214 B214
      (by decide +kernel) (by decide +kernel) rfl T214),
    Or.inl (PublishedFull.of_table (stencil models[1]! 116) P215 W215 B215
      (by decide +kernel) (by decide +kernel) rfl T215),
    Or.inl (PublishedFull.of_table (stencil models[1]! 332) P216 W216 B216
      (by decide +kernel) (by decide +kernel) rfl T216),
    Or.inl (PublishedFull.of_table (stencil models[1]! 818) P217 W217 B217
      (by decide +kernel) (by decide +kernel) rfl T217),
    Or.inl (PublishedFull.of_table (stencil models[1]! 104) P218 W218 B218
      (by decide +kernel) (by decide +kernel) rfl T218),
    Or.inl (PublishedFull.of_table (stencil models[1]! 128) P219 W219 B219
      (by decide +kernel) (by decide +kernel) rfl T219),
    Or.inl (PublishedFull.of_table (stencil models[1]! 137) P220 W220 B220
      (by decide +kernel) (by decide +kernel) rfl T220),
    Or.inl (PublishedFull.of_table (stencil models[1]! 59) P221 W221 B221
      (by decide +kernel) (by decide +kernel) rfl T221),
    Or.inl (PublishedFull.of_table (stencil models[1]! 140) P222 W222 B222
      (by decide +kernel) (by decide +kernel) rfl T222),
    Or.inl (PublishedFull.of_table (stencil models[1]! 65) P223 W223 B223
      (by decide +kernel) (by decide +kernel) rfl T223),
    Or.inl (PublishedFull.of_table (stencil models[1]! 146) P224 W224 B224
      (by decide +kernel) (by decide +kernel) rfl T224),
    Or.inl (PublishedFull.of_table (stencil models[1]! 380) P225 W225 B225
      (by decide +kernel) (by decide +kernel) rfl T225),
    Or.inl (PublishedFull.of_table (stencil models[1]! 866) P226 W226 B226
      (by decide +kernel) (by decide +kernel) rfl T226),
    Or.inl (PublishedFull.of_table (stencil models[1]! 191) P227 W227 B227
      (by decide +kernel) (by decide +kernel) rfl T227),
    Or.inl (PublishedFull.of_table (stencil models[1]! 572) P228 W228 B228
      (by decide +kernel) (by decide +kernel) rfl T228),
    Published.Row.of_plan (stencil models[1]! 596) P229 W229 B229 S229
      (by decide +kernel) (by decide +kernel) T229 plan229 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1544) P230 W230 B230
      (by decide +kernel) (by decide +kernel) rfl T230),
    Published.Row.of_plan (stencil models[1]! 1568) P231 W231 B231 S231
      (by decide +kernel) (by decide +kernel) T231 plan231 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 105) P232 W232 B232
      (by decide +kernel) (by decide +kernel) rfl T232),
    Or.inl (PublishedFull.of_table (stencil models[1]! 25) P233 W233 B233
      (by decide +kernel) (by decide +kernel) rfl T233),
    Or.inl (PublishedFull.of_table (stencil models[1]! 106) P234 W234 B234
      (by decide +kernel) (by decide +kernel) rfl T234),
    Or.inl (PublishedFull.of_table (stencil models[1]! 51) P235 W235 B235
      (by decide +kernel) (by decide +kernel) rfl T235),
    Or.inl (PublishedFull.of_table (stencil models[1]! 132) P236 W236 B236
      (by decide +kernel) (by decide +kernel) rfl T236),
    Or.inl (PublishedFull.of_table (stencil models[1]! 348) P237 W237 B237
      (by decide +kernel) (by decide +kernel) rfl T237),
    Or.inl (PublishedFull.of_table (stencil models[1]! 834) P238 W238 B238
      (by decide +kernel) (by decide +kernel) rfl T238),
    Or.inl (PublishedFull.of_table (stencil models[1]! 142) P239 W239 B239
      (by decide +kernel) (by decide +kernel) rfl T239),
    Or.inl (PublishedFull.of_table (stencil models[1]! 150) P240 W240 B240
      (by decide +kernel) (by decide +kernel) rfl T240),
    Or.inl (PublishedFull.of_table (stencil models[1]! 177) P241 W241 B241
      (by decide +kernel) (by decide +kernel) rfl T241),
    Or.inl (PublishedFull.of_table (stencil models[1]! 574) P242 W242 B242
      (by decide +kernel) (by decide +kernel) rfl T242),
    Published.Row.of_plan (stencil models[1]! 582) P243 W243 B243 S243
      (by decide +kernel) (by decide +kernel) T243 plan243 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 1546) P244 W244 B244
      (by decide +kernel) (by decide +kernel) rfl T244),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests1Page2
