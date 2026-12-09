module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook31
public import Draft.Core.GateRowsData.cubeBook32

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans19

open GateSheet

def rows : List ModeRow := [
  cubeModes.m196894,
  cubeModes.m177940,
  cubeModes.m238402,
  cubeModes.m181540,
  cubeModes.m63442,
  cubeModes.m24076,
  cubeModes.m10954,
  cubeModes.m61984,
  cubeModes.m236458,
  cubeModes.m118360,
  cubeModes.m61498,
  cubeModes.m179434,
  cubeModes.m354340,
  cubeModes.m236242,
  cubeModes.m179380,
  cubeModes.m314932,
  cubeModes.m419908,
  cubeModes.m80923,
  cubeModes.m258070,
  cubeModes.m139972,
  cubeModes.m100606,
  cubeModes.m185899,
  cubeModes.m363046,
  cubeModes.m244948,
  cubeModes.m205582,
  cubeModes.m87484,
  cubeModes.m192460,
  cubeModes.m201208,
  cubeModes.m83110,
  cubeModes.m43744,
  cubeModes.m188086,
  cubeModes.m69988,
  cubeModes.m30622,
  cubeModes.m17500,
  cubeModes.m295978,
  cubeModes.m138514,
  cubeModes.m243490,
  cubeModes.m125392,
  cubeModes.m239116,
  cubeModes.m121018,
  cubeModes.m81652,
  cubeModes.m186628,
  cubeModes.m68530,
  cubeModes.m29164,
  cubeModes.m16042,
  cubeModes.m11668,
  cubeModes.m119560,
  cubeModes.m67072]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook31.complete196894,
   cubeBook31.complete177940,
   cubeBook31.complete238402,
   cubeBook31.complete181540,
   cubeBook31.complete63442,
   cubeBook31.complete24076,
   cubeBook31.complete10954,
   cubeBook31.complete61984,
   cubeBook31.complete236458,
   cubeBook31.complete118360,
   cubeBook31.complete61498,
   cubeBook31.complete179434,
   cubeBook31.complete354340,
   cubeBook31.complete236242,
   cubeBook31.complete179380,
   cubeBook31.complete314932,
   cubeBook31.complete419908,
   cubeBook31.complete80923,
   cubeBook31.complete258070,
   cubeBook31.complete139972,
   cubeBook31.complete100606,
   cubeBook31.complete185899,
   cubeBook32.complete363046,
   cubeBook32.complete244948,
   cubeBook32.complete205582,
   cubeBook32.complete87484,
   cubeBook32.complete192460,
   cubeBook32.complete201208,
   cubeBook32.complete83110,
   cubeBook32.complete43744,
   cubeBook32.complete188086,
   cubeBook32.complete69988,
   cubeBook32.complete30622,
   cubeBook32.complete17500,
   cubeBook32.complete295978,
   cubeBook32.complete138514,
   cubeBook32.complete243490,
   cubeBook32.complete125392,
   cubeBook32.complete239116,
   cubeBook32.complete121018,
   cubeBook32.complete81652,
   cubeBook32.complete186628,
   cubeBook32.complete68530,
   cubeBook32.complete29164,
   cubeBook32.complete16042,
   cubeBook32.complete11668,
   cubeBook32.complete119560,
   cubeBook32.complete67072,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans19
