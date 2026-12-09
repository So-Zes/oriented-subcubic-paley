module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook24
public import Draft.Core.GateRowsData.cubeBook25
public import Draft.Core.GateRowsData.cubeBook26

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans15

open GateSheet

def rows : List ModeRow := [
  cubeModes.m41878,
  cubeModes.m28756,
  cubeModes.m355348,
  cubeModes.m237250,
  cubeModes.m119152,
  cubeModes.m197884,
  cubeModes.m79786,
  cubeModes.m40420,
  cubeModes.m184762,
  cubeModes.m66664,
  cubeModes.m27298,
  cubeModes.m14176,
  cubeModes.m22924,
  cubeModes.m60832,
  cubeModes.m197398,
  cubeModes.m79300,
  cubeModes.m39934,
  cubeModes.m26812,
  cubeModes.m197722,
  cubeModes.m22762,
  cubeModes.m178768,
  cubeModes.m60670,
  cubeModes.m21304,
  cubeModes.m8182,
  cubeModes.m197236,
  cubeModes.m39772,
  cubeModes.m20818,
  cubeModes.m275590,
  cubeModes.m380566,
  cubeModes.m218728,
  cubeModes.m100630,
  cubeModes.m205606,
  cubeModes.m48142,
  cubeModes.m43768,
  cubeModes.m30646,
  cubeModes.m79489,
  cubeModes.m256636,
  cubeModes.m138538,
  cubeModes.m99172,
  cubeModes.m184465,
  cubeModes.m361612,
  cubeModes.m243514,
  cubeModes.m204148,
  cubeModes.m86050,
  cubeModes.m191026,
  cubeModes.m199774,
  cubeModes.m81676,
  cubeModes.m42310]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook24.complete41878,
   cubeBook24.complete28756,
   cubeBook24.complete355348,
   cubeBook24.complete237250,
   cubeBook24.complete119152,
   cubeBook24.complete197884,
   cubeBook24.complete79786,
   cubeBook25.complete40420,
   cubeBook25.complete184762,
   cubeBook25.complete66664,
   cubeBook25.complete27298,
   cubeBook25.complete14176,
   cubeBook25.complete22924,
   cubeBook25.complete60832,
   cubeBook25.complete197398,
   cubeBook25.complete79300,
   cubeBook25.complete39934,
   cubeBook25.complete26812,
   cubeBook25.complete197722,
   cubeBook25.complete22762,
   cubeBook25.complete178768,
   cubeBook25.complete60670,
   cubeBook25.complete21304,
   cubeBook25.complete8182,
   cubeBook25.complete197236,
   cubeBook25.complete39772,
   cubeBook25.complete20818,
   cubeBook25.complete275590,
   cubeBook25.complete380566,
   cubeBook25.complete218728,
   cubeBook25.complete100630,
   cubeBook25.complete205606,
   cubeBook25.complete48142,
   cubeBook25.complete43768,
   cubeBook25.complete30646,
   cubeBook25.complete79489,
   cubeBook26.complete256636,
   cubeBook26.complete138538,
   cubeBook26.complete99172,
   cubeBook26.complete184465,
   cubeBook26.complete361612,
   cubeBook26.complete243514,
   cubeBook26.complete204148,
   cubeBook26.complete86050,
   cubeBook26.complete191026,
   cubeBook26.complete199774,
   cubeBook26.complete81676,
   cubeBook26.complete42310,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans15
