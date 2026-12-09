module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook13
public import Draft.Core.GateRowsData.cubeBook14

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans8

open GateSheet

def rows : List ModeRow := [
  cubeModes.m199182,
  cubeModes.m24222,
  cubeModes.m355188,
  cubeModes.m237090,
  cubeModes.m197724,
  cubeModes.m184602,
  cubeModes.m180228,
  cubeModes.m62130,
  cubeModes.m22764,
  cubeModes.m9642,
  cubeModes.m178770,
  cubeModes.m60672,
  cubeModes.m21306,
  cubeModes.m8184,
  cubeModes.m354702,
  cubeModes.m236604,
  cubeModes.m197238,
  cubeModes.m79140,
  cubeModes.m39774,
  cubeModes.m184116,
  cubeModes.m26652,
  cubeModes.m22278,
  cubeModes.m178284,
  cubeModes.m60186,
  cubeModes.m20820,
  cubeModes.m7698,
  cubeModes.m20334,
  cubeModes.m262470,
  cubeModes.m367446,
  cubeModes.m28461,
  cubeModes.m205608,
  cubeModes.m87510,
  cubeModes.m48144,
  cubeModes.m192486,
  cubeModes.m35022,
  cubeModes.m30648,
  cubeModes.m17526,
  cubeModes.m66369,
  cubeModes.m243516,
  cubeModes.m125418,
  cubeModes.m86052,
  cubeModes.m191028,
  cubeModes.m72930,
  cubeModes.m186654,
  cubeModes.m68556,
  cubeModes.m29190,
  cubeModes.m16068,
  cubeModes.m67098]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook13.complete199182,
   cubeBook13.complete24222,
   cubeBook13.complete355188,
   cubeBook13.complete237090,
   cubeBook13.complete197724,
   cubeBook13.complete184602,
   cubeBook13.complete180228,
   cubeBook13.complete62130,
   cubeBook13.complete22764,
   cubeBook13.complete9642,
   cubeBook13.complete178770,
   cubeBook13.complete60672,
   cubeBook13.complete21306,
   cubeBook13.complete8184,
   cubeBook13.complete354702,
   cubeBook13.complete236604,
   cubeBook13.complete197238,
   cubeBook13.complete79140,
   cubeBook13.complete39774,
   cubeBook13.complete184116,
   cubeBook14.complete26652,
   cubeBook14.complete22278,
   cubeBook14.complete178284,
   cubeBook14.complete60186,
   cubeBook14.complete20820,
   cubeBook14.complete7698,
   cubeBook14.complete20334,
   cubeBook14.complete262470,
   cubeBook14.complete367446,
   cubeBook14.complete28461,
   cubeBook14.complete205608,
   cubeBook14.complete87510,
   cubeBook14.complete48144,
   cubeBook14.complete192486,
   cubeBook14.complete35022,
   cubeBook14.complete30648,
   cubeBook14.complete17526,
   cubeBook14.complete66369,
   cubeBook14.complete243516,
   cubeBook14.complete125418,
   cubeBook14.complete86052,
   cubeBook14.complete191028,
   cubeBook14.complete72930,
   cubeBook14.complete186654,
   cubeBook14.complete68556,
   cubeBook14.complete29190,
   cubeBook14.complete16068,
   cubeBook14.complete67098,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans8
