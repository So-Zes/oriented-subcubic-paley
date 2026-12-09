module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook16
public import Draft.Core.GateRowsData.cubeBook17
public import Draft.Core.GateRowsData.cubeBook18

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans10

open GateSheet

def rows : List ModeRow := [
  cubeModes.m244956,
  cubeModes.m188094,
  cubeModes.m69996,
  cubeModes.m30630,
  cubeModes.m17508,
  cubeModes.m68538,
  cubeModes.m11676,
  cubeModes.m295500,
  cubeModes.m138036,
  cubeModes.m243012,
  cubeModes.m124914,
  cubeModes.m238638,
  cubeModes.m120540,
  cubeModes.m81174,
  cubeModes.m186150,
  cubeModes.m68052,
  cubeModes.m28686,
  cubeModes.m15564,
  cubeModes.m11190,
  cubeModes.m119082,
  cubeModes.m66594,
  cubeModes.m118596,
  cubeModes.m66108,
  cubeModes.m413436,
  cubeModes.m179427,
  cubeModes.m356574,
  cubeModes.m238476,
  cubeModes.m199110,
  cubeModes.m185988,
  cubeModes.m181614,
  cubeModes.m63516,
  cubeModes.m24150,
  cubeModes.m11028,
  cubeModes.m237018,
  cubeModes.m180156,
  cubeModes.m62058,
  cubeModes.m22692,
  cubeModes.m9570,
  cubeModes.m60600,
  cubeModes.m354630,
  cubeModes.m236532,
  cubeModes.m118434,
  cubeModes.m197166,
  cubeModes.m79068,
  cubeModes.m184044,
  cubeModes.m65946,
  cubeModes.m179670,
  cubeModes.m61572]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook16.complete244956,
   cubeBook16.complete188094,
   cubeBook16.complete69996,
   cubeBook16.complete30630,
   cubeBook16.complete17508,
   cubeBook16.complete68538,
   cubeBook16.complete11676,
   cubeBook16.complete295500,
   cubeBook16.complete138036,
   cubeBook16.complete243012,
   cubeBook16.complete124914,
   cubeBook16.complete238638,
   cubeBook17.complete120540,
   cubeBook17.complete81174,
   cubeBook17.complete186150,
   cubeBook17.complete68052,
   cubeBook17.complete28686,
   cubeBook17.complete15564,
   cubeBook17.complete11190,
   cubeBook17.complete119082,
   cubeBook17.complete66594,
   cubeBook17.complete118596,
   cubeBook17.complete66108,
   cubeBook17.complete413436,
   cubeBook17.complete179427,
   cubeBook17.complete356574,
   cubeBook17.complete238476,
   cubeBook17.complete199110,
   cubeBook17.complete185988,
   cubeBook17.complete181614,
   cubeBook17.complete63516,
   cubeBook17.complete24150,
   cubeBook17.complete11028,
   cubeBook17.complete237018,
   cubeBook17.complete180156,
   cubeBook17.complete62058,
   cubeBook17.complete22692,
   cubeBook17.complete9570,
   cubeBook17.complete60600,
   cubeBook17.complete354630,
   cubeBook17.complete236532,
   cubeBook17.complete118434,
   cubeBook18.complete197166,
   cubeBook18.complete79068,
   cubeBook18.complete184044,
   cubeBook18.complete65946,
   cubeBook18.complete179670,
   cubeBook18.complete61572,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans10
