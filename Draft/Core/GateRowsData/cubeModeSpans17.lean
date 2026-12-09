module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook28
public import Draft.Core.GateRowsData.cubeBook29

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans17

open GateSheet

def rows : List ModeRow := [
  cubeModes.m8074,
  cubeModes.m39664,
  cubeModes.m258076,
  cubeModes.m201214,
  cubeModes.m83116,
  cubeModes.m43750,
  cubeModes.m30628,
  cubeModes.m295984,
  cubeModes.m61975,
  cubeModes.m239122,
  cubeModes.m121024,
  cubeModes.m81658,
  cubeModes.m68536,
  cubeModes.m182260,
  cubeModes.m64162,
  cubeModes.m24796,
  cubeModes.m11674,
  cubeModes.m119566,
  cubeModes.m62704,
  cubeModes.m236449,
  cubeModes.m413596,
  cubeModes.m295498,
  cubeModes.m256132,
  cubeModes.m138034,
  cubeModes.m243010,
  cubeModes.m356734,
  cubeModes.m238636,
  cubeModes.m120538,
  cubeModes.m199270,
  cubeModes.m81172,
  cubeModes.m41806,
  cubeModes.m186148,
  cubeModes.m68050,
  cubeModes.m28684,
  cubeModes.m15562,
  cubeModes.m24310,
  cubeModes.m237178,
  cubeModes.m119080,
  cubeModes.m79714,
  cubeModes.m66592,
  cubeModes.m62218,
  cubeModes.m236692,
  cubeModes.m118594,
  cubeModes.m79228,
  cubeModes.m66106,
  cubeModes.m199108,
  cubeModes.m24148,
  cubeModes.m237016]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook28.complete8074,
   cubeBook28.complete39664,
   cubeBook28.complete258076,
   cubeBook28.complete201214,
   cubeBook28.complete83116,
   cubeBook28.complete43750,
   cubeBook28.complete30628,
   cubeBook28.complete295984,
   cubeBook28.complete61975,
   cubeBook28.complete239122,
   cubeBook28.complete121024,
   cubeBook28.complete81658,
   cubeBook28.complete68536,
   cubeBook28.complete182260,
   cubeBook28.complete64162,
   cubeBook28.complete24796,
   cubeBook28.complete11674,
   cubeBook28.complete119566,
   cubeBook28.complete62704,
   cubeBook28.complete236449,
   cubeBook28.complete413596,
   cubeBook28.complete295498,
   cubeBook28.complete256132,
   cubeBook28.complete138034,
   cubeBook28.complete243010,
   cubeBook28.complete356734,
   cubeBook28.complete238636,
   cubeBook28.complete120538,
   cubeBook28.complete199270,
   cubeBook29.complete81172,
   cubeBook29.complete41806,
   cubeBook29.complete186148,
   cubeBook29.complete68050,
   cubeBook29.complete28684,
   cubeBook29.complete15562,
   cubeBook29.complete24310,
   cubeBook29.complete237178,
   cubeBook29.complete119080,
   cubeBook29.complete79714,
   cubeBook29.complete66592,
   cubeBook29.complete62218,
   cubeBook29.complete236692,
   cubeBook29.complete118594,
   cubeBook29.complete79228,
   cubeBook29.complete66106,
   cubeBook29.complete199108,
   cubeBook29.complete24148,
   cubeBook29.complete237016,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans17
