module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook34
public import Draft.Core.GateRowsData.cubeBook35
public import Draft.Core.GateRowsData.cubeBook36

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans21

open GateSheet

def rows : List ModeRow := [
  cubeModes.m41584,
  cubeModes.m185926,
  cubeModes.m28462,
  cubeModes.m236956,
  cubeModes.m118858,
  cubeModes.m79492,
  cubeModes.m184468,
  cubeModes.m66370,
  cubeModes.m9508,
  cubeModes.m79006,
  cubeModes.m183982,
  cubeModes.m354406,
  cubeModes.m196942,
  cubeModes.m177988,
  cubeModes.m196888,
  cubeModes.m413356,
  cubeModes.m295258,
  cubeModes.m356494,
  cubeModes.m238396,
  cubeModes.m120298,
  cubeModes.m199030,
  cubeModes.m80932,
  cubeModes.m185908,
  cubeModes.m67810,
  cubeModes.m181534,
  cubeModes.m63436,
  cubeModes.m24070,
  cubeModes.m10948,
  cubeModes.m236938,
  cubeModes.m118840,
  cubeModes.m61978,
  cubeModes.m236452,
  cubeModes.m118354,
  cubeModes.m61492,
  cubeModes.m354388,
  cubeModes.m236290,
  cubeModes.m179428,
  cubeModes.m354334,
  cubeModes.m236236,
  cubeModes.m179374,
  cubeModes.m295252,
  cubeModes.m238390,
  cubeModes.m120292,
  cubeModes.m80926,
  cubeModes.m185902,
  cubeModes.m67804,
  cubeModes.m10942,
  cubeModes.m118834]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook34.complete41584,
   cubeBook34.complete185926,
   cubeBook34.complete28462,
   cubeBook34.complete236956,
   cubeBook34.complete118858,
   cubeBook34.complete79492,
   cubeBook34.complete184468,
   cubeBook34.complete66370,
   cubeBook34.complete9508,
   cubeBook34.complete79006,
   cubeBook34.complete183982,
   cubeBook34.complete354406,
   cubeBook34.complete196942,
   cubeBook34.complete177988,
   cubeBook35.complete196888,
   cubeBook35.complete413356,
   cubeBook35.complete295258,
   cubeBook35.complete356494,
   cubeBook35.complete238396,
   cubeBook35.complete120298,
   cubeBook35.complete199030,
   cubeBook35.complete80932,
   cubeBook35.complete185908,
   cubeBook35.complete67810,
   cubeBook35.complete181534,
   cubeBook35.complete63436,
   cubeBook35.complete24070,
   cubeBook35.complete10948,
   cubeBook35.complete236938,
   cubeBook35.complete118840,
   cubeBook35.complete61978,
   cubeBook35.complete236452,
   cubeBook35.complete118354,
   cubeBook35.complete61492,
   cubeBook35.complete354388,
   cubeBook35.complete236290,
   cubeBook35.complete179428,
   cubeBook35.complete354334,
   cubeBook35.complete236236,
   cubeBook35.complete179374,
   cubeBook35.complete295252,
   cubeBook35.complete238390,
   cubeBook35.complete120292,
   cubeBook35.complete80926,
   cubeBook36.complete185902,
   cubeBook36.complete67804,
   cubeBook36.complete10942,
   cubeBook36.complete118834,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans21
