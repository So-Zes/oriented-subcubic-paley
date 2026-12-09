module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook21
public import Draft.Core.GateRowsData.cubeBook22
public import Draft.Core.GateRowsData.cubeBook23

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans13

open GateSheet

def rows : List ModeRow := [
  cubeModes.m66426,
  cubeModes.m9564,
  cubeModes.m236526,
  cubeModes.m118428,
  cubeModes.m79062,
  cubeModes.m184038,
  cubeModes.m65940,
  cubeModes.m9078,
  cubeModes.m236364,
  cubeModes.m196998,
  cubeModes.m183876,
  cubeModes.m179502,
  cubeModes.m178044,
  cubeModes.m177558,
  cubeModes.m242790,
  cubeModes.m185928,
  cubeModes.m67830,
  cubeModes.m28464,
  cubeModes.m15342,
  cubeModes.m66372,
  cubeModes.m65886,
  cubeModes.m354408,
  cubeModes.m236310,
  cubeModes.m196944,
  cubeModes.m183822,
  cubeModes.m183768,
  cubeModes.m295260,
  cubeModes.m238398,
  cubeModes.m120300,
  cubeModes.m80934,
  cubeModes.m185910,
  cubeModes.m67812,
  cubeModes.m10950,
  cubeModes.m118842,
  cubeModes.m118356,
  cubeModes.m354390,
  cubeModes.m236292,
  cubeModes.m179430,
  cubeModes.m236238,
  cubeModes.m50302,
  cubeModes.m88210,
  cubeModes.m31348,
  cubeModes.m126118,
  cubeModes.m69256,
  cubeModes.m12394,
  cubeModes.m157708,
  cubeModes.m262684,
  cubeModes.m100846]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook21.complete66426,
   cubeBook21.complete9564,
   cubeBook21.complete236526,
   cubeBook21.complete118428,
   cubeBook21.complete79062,
   cubeBook21.complete184038,
   cubeBook21.complete65940,
   cubeBook21.complete9078,
   cubeBook21.complete236364,
   cubeBook21.complete196998,
   cubeBook21.complete183876,
   cubeBook21.complete179502,
   cubeBook21.complete178044,
   cubeBook21.complete177558,
   cubeBook22.complete242790,
   cubeBook22.complete185928,
   cubeBook22.complete67830,
   cubeBook22.complete28464,
   cubeBook22.complete15342,
   cubeBook22.complete66372,
   cubeBook22.complete65886,
   cubeBook22.complete354408,
   cubeBook22.complete236310,
   cubeBook22.complete196944,
   cubeBook22.complete183822,
   cubeBook22.complete183768,
   cubeBook22.complete295260,
   cubeBook22.complete238398,
   cubeBook22.complete120300,
   cubeBook22.complete80934,
   cubeBook22.complete185910,
   cubeBook22.complete67812,
   cubeBook22.complete10950,
   cubeBook22.complete118842,
   cubeBook22.complete118356,
   cubeBook22.complete354390,
   cubeBook22.complete236292,
   cubeBook22.complete179430,
   cubeBook22.complete236238,
   cubeBook22.complete50302,
   cubeBook22.complete88210,
   cubeBook22.complete31348,
   cubeBook22.complete126118,
   cubeBook22.complete69256,
   cubeBook23.complete12394,
   cubeBook23.complete157708,
   cubeBook23.complete262684,
   cubeBook23.complete100846,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans13
