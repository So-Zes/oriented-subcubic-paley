module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook26
public import Draft.Core.GateRowsData.cubeBook27

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans16

open GateSheet

def rows : List ModeRow := [
  cubeModes.m186652,
  cubeModes.m68554,
  cubeModes.m29188,
  cubeModes.m16066,
  cubeModes.m237682,
  cubeModes.m119584,
  cubeModes.m80218,
  cubeModes.m185194,
  cubeModes.m67096,
  cubeModes.m27730,
  cubeModes.m14608,
  cubeModes.m10234,
  cubeModes.m98686,
  cubeModes.m203662,
  cubeModes.m41824,
  cubeModes.m28702,
  cubeModes.m79732,
  cubeModes.m184708,
  cubeModes.m66610,
  cubeModes.m27244,
  cubeModes.m14122,
  cubeModes.m26758,
  cubeModes.m374086,
  cubeModes.m216622,
  cubeModes.m199126,
  cubeModes.m41662,
  cubeModes.m355132,
  cubeModes.m237034,
  cubeModes.m197668,
  cubeModes.m79570,
  cubeModes.m40204,
  cubeModes.m184546,
  cubeModes.m27082,
  cubeModes.m22708,
  cubeModes.m178714,
  cubeModes.m60616,
  cubeModes.m21250,
  cubeModes.m8128,
  cubeModes.m197182,
  cubeModes.m39718,
  cubeModes.m20764,
  cubeModes.m216568,
  cubeModes.m41608,
  cubeModes.m197614,
  cubeModes.m79516,
  cubeModes.m40150,
  cubeModes.m184492,
  cubeModes.m27028]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook26.complete186652,
   cubeBook26.complete68554,
   cubeBook26.complete29188,
   cubeBook26.complete16066,
   cubeBook26.complete237682,
   cubeBook26.complete119584,
   cubeBook26.complete80218,
   cubeBook26.complete185194,
   cubeBook26.complete67096,
   cubeBook26.complete27730,
   cubeBook26.complete14608,
   cubeBook26.complete10234,
   cubeBook26.complete98686,
   cubeBook26.complete203662,
   cubeBook26.complete41824,
   cubeBook26.complete28702,
   cubeBook26.complete79732,
   cubeBook26.complete184708,
   cubeBook27.complete66610,
   cubeBook27.complete27244,
   cubeBook27.complete14122,
   cubeBook27.complete26758,
   cubeBook27.complete374086,
   cubeBook27.complete216622,
   cubeBook27.complete199126,
   cubeBook27.complete41662,
   cubeBook27.complete355132,
   cubeBook27.complete237034,
   cubeBook27.complete197668,
   cubeBook27.complete79570,
   cubeBook27.complete40204,
   cubeBook27.complete184546,
   cubeBook27.complete27082,
   cubeBook27.complete22708,
   cubeBook27.complete178714,
   cubeBook27.complete60616,
   cubeBook27.complete21250,
   cubeBook27.complete8128,
   cubeBook27.complete197182,
   cubeBook27.complete39718,
   cubeBook27.complete20764,
   cubeBook27.complete216568,
   cubeBook27.complete41608,
   cubeBook27.complete197614,
   cubeBook27.complete79516,
   cubeBook27.complete40150,
   cubeBook27.complete184492,
   cubeBook27.complete27028,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans16
