module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook18
public import Draft.Core.GateRowsData.cubeBook19

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans11

open GateSheet

def rows : List ModeRow := [
  cubeModes.m22206,
  cubeModes.m9084,
  cubeModes.m60114,
  cubeModes.m59628,
  cubeModes.m354468,
  cubeModes.m179508,
  cubeModes.m178050,
  cubeModes.m177564,
  cubeModes.m236235,
  cubeModes.m413382,
  cubeModes.m295284,
  cubeModes.m255918,
  cubeModes.m360894,
  cubeModes.m242796,
  cubeModes.m356520,
  cubeModes.m238422,
  cubeModes.m120324,
  cubeModes.m199056,
  cubeModes.m80958,
  cubeModes.m41592,
  cubeModes.m185934,
  cubeModes.m67836,
  cubeModes.m28470,
  cubeModes.m15348,
  cubeModes.m10974,
  cubeModes.m236964,
  cubeModes.m118866,
  cubeModes.m79500,
  cubeModes.m184476,
  cubeModes.m66378,
  cubeModes.m9516,
  cubeModes.m236478,
  cubeModes.m118380,
  cubeModes.m79014,
  cubeModes.m183990,
  cubeModes.m65892,
  cubeModes.m9030,
  cubeModes.m354414,
  cubeModes.m236316,
  cubeModes.m196950,
  cubeModes.m183828,
  cubeModes.m179454,
  cubeModes.m177996,
  cubeModes.m177510,
  cubeModes.m354360,
  cubeModes.m236262,
  cubeModes.m196896,
  cubeModes.m183774]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook18.complete22206,
   cubeBook18.complete9084,
   cubeBook18.complete60114,
   cubeBook18.complete59628,
   cubeBook18.complete354468,
   cubeBook18.complete179508,
   cubeBook18.complete178050,
   cubeBook18.complete177564,
   cubeBook18.complete236235,
   cubeBook18.complete413382,
   cubeBook18.complete295284,
   cubeBook18.complete255918,
   cubeBook18.complete360894,
   cubeBook18.complete242796,
   cubeBook18.complete356520,
   cubeBook18.complete238422,
   cubeBook18.complete120324,
   cubeBook18.complete199056,
   cubeBook18.complete80958,
   cubeBook18.complete41592,
   cubeBook18.complete185934,
   cubeBook18.complete67836,
   cubeBook18.complete28470,
   cubeBook18.complete15348,
   cubeBook19.complete10974,
   cubeBook19.complete236964,
   cubeBook19.complete118866,
   cubeBook19.complete79500,
   cubeBook19.complete184476,
   cubeBook19.complete66378,
   cubeBook19.complete9516,
   cubeBook19.complete236478,
   cubeBook19.complete118380,
   cubeBook19.complete79014,
   cubeBook19.complete183990,
   cubeBook19.complete65892,
   cubeBook19.complete9030,
   cubeBook19.complete354414,
   cubeBook19.complete236316,
   cubeBook19.complete196950,
   cubeBook19.complete183828,
   cubeBook19.complete179454,
   cubeBook19.complete177996,
   cubeBook19.complete177510,
   cubeBook19.complete354360,
   cubeBook19.complete236262,
   cubeBook19.complete196896,
   cubeBook19.complete183774,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans11
