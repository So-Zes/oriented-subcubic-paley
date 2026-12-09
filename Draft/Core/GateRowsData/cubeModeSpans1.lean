module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook1
public import Draft.Core.GateRowsData.cubeBook2
public import Draft.Core.GateRowsData.cubeBook3

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans1

open GateSheet

def rows : List ModeRow := [
  cubeModes.m16308,
  cubeModes.m67338,
  cubeModes.m14850,
  cubeModes.m33318,
  cubeModes.m14364,
  cubeModes.m204228,
  cubeModes.m29268,
  cubeModes.m185274,
  cubeModes.m67176,
  cubeModes.m27810,
  cubeModes.m14688,
  cubeModes.m10314,
  cubeModes.m216864,
  cubeModes.m98766,
  cubeModes.m203742,
  cubeModes.m46278,
  cubeModes.m41904,
  cubeModes.m28782,
  cubeModes.m197910,
  cubeModes.m79812,
  cubeModes.m40446,
  cubeModes.m184788,
  cubeModes.m66690,
  cubeModes.m27324,
  cubeModes.m14202,
  cubeModes.m8370,
  cubeModes.m39960,
  cubeModes.m26838,
  cubeModes.m197748,
  cubeModes.m22788,
  cubeModes.m178794,
  cubeModes.m60696,
  cubeModes.m21330,
  cubeModes.m8208,
  cubeModes.m197262,
  cubeModes.m39798,
  cubeModes.m20844,
  cubeModes.m223128,
  cubeModes.m48168,
  cubeModes.m204174,
  cubeModes.m86076,
  cubeModes.m46710,
  cubeModes.m191052,
  cubeModes.m33588,
  cubeModes.m29214,
  cubeModes.m16092,
  cubeModes.m185220,
  cubeModes.m67122]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook1.complete16308,
   cubeBook1.complete67338,
   cubeBook1.complete14850,
   cubeBook1.complete33318,
   cubeBook1.complete14364,
   cubeBook1.complete204228,
   cubeBook1.complete29268,
   cubeBook2.complete185274,
   cubeBook2.complete67176,
   cubeBook2.complete27810,
   cubeBook2.complete14688,
   cubeBook2.complete10314,
   cubeBook2.complete216864,
   cubeBook2.complete98766,
   cubeBook2.complete203742,
   cubeBook2.complete46278,
   cubeBook2.complete41904,
   cubeBook2.complete28782,
   cubeBook2.complete197910,
   cubeBook2.complete79812,
   cubeBook2.complete40446,
   cubeBook2.complete184788,
   cubeBook2.complete66690,
   cubeBook2.complete27324,
   cubeBook2.complete14202,
   cubeBook2.complete8370,
   cubeBook2.complete39960,
   cubeBook2.complete26838,
   cubeBook2.complete197748,
   cubeBook2.complete22788,
   cubeBook2.complete178794,
   cubeBook2.complete60696,
   cubeBook2.complete21330,
   cubeBook2.complete8208,
   cubeBook2.complete197262,
   cubeBook2.complete39798,
   cubeBook3.complete20844,
   cubeBook3.complete223128,
   cubeBook3.complete48168,
   cubeBook3.complete204174,
   cubeBook3.complete86076,
   cubeBook3.complete46710,
   cubeBook3.complete191052,
   cubeBook3.complete33588,
   cubeBook3.complete29214,
   cubeBook3.complete16092,
   cubeBook3.complete185220,
   cubeBook3.complete67122,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans1
