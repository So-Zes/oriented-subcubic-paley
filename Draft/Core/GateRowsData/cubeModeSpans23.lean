module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook37
public import Draft.Core.GateRowsData.cubeBook38
public import Draft.Core.GateRowsData.cubeBook39

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans23

open GateSheet

def rows : List ModeRow := [
  cubeModes.m237008,
  cubeModes.m197642,
  cubeModes.m79544,
  cubeModes.m184520,
  cubeModes.m22682,
  cubeModes.m60590,
  cubeModes.m197156,
  cubeModes.m374006,
  cubeModes.m199046,
  cubeModes.m41582,
  cubeModes.m355052,
  cubeModes.m236954,
  cubeModes.m197588,
  cubeModes.m79490,
  cubeModes.m184466,
  cubeModes.m22628,
  cubeModes.m60536,
  cubeModes.m197102,
  cubeModes.m413354,
  cubeModes.m356492,
  cubeModes.m238394,
  cubeModes.m199028,
  cubeModes.m80930,
  cubeModes.m185906,
  cubeModes.m24068,
  cubeModes.m236936,
  cubeModes.m118838,
  cubeModes.m61976,
  cubeModes.m236450,
  cubeModes.m354386,
  cubeModes.m354332,
  cubeModes.m413348,
  cubeModes.m356486,
  cubeModes.m238388,
  cubeModes.m199022,
  cubeModes.m80924,
  cubeModes.m185900,
  cubeModes.m24062,
  cubeModes.m236930,
  cubeModes.m118832,
  cubeModes.m61970,
  cubeModes.m236444,
  cubeModes.m354380,
  cubeModes.m354326]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook37.complete237008,
   cubeBook37.complete197642,
   cubeBook37.complete79544,
   cubeBook37.complete184520,
   cubeBook38.complete22682,
   cubeBook38.complete60590,
   cubeBook38.complete197156,
   cubeBook38.complete374006,
   cubeBook38.complete199046,
   cubeBook38.complete41582,
   cubeBook38.complete355052,
   cubeBook38.complete236954,
   cubeBook38.complete197588,
   cubeBook38.complete79490,
   cubeBook38.complete184466,
   cubeBook38.complete22628,
   cubeBook38.complete60536,
   cubeBook38.complete197102,
   cubeBook38.complete413354,
   cubeBook38.complete356492,
   cubeBook38.complete238394,
   cubeBook38.complete199028,
   cubeBook38.complete80930,
   cubeBook38.complete185906,
   cubeBook38.complete24068,
   cubeBook38.complete236936,
   cubeBook38.complete118838,
   cubeBook38.complete61976,
   cubeBook38.complete236450,
   cubeBook38.complete354386,
   cubeBook38.complete354332,
   cubeBook38.complete413348,
   cubeBook38.complete356486,
   cubeBook38.complete238388,
   cubeBook39.complete199022,
   cubeBook39.complete80924,
   cubeBook39.complete185900,
   cubeBook39.complete24062,
   cubeBook39.complete236930,
   cubeBook39.complete118832,
   cubeBook39.complete61970,
   cubeBook39.complete236444,
   cubeBook39.complete354380,
   cubeBook39.complete354326,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans23
