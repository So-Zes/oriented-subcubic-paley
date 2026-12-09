module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook14
public import Draft.Core.GateRowsData.cubeBook15
public import Draft.Core.GateRowsData.cubeBook16

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans9

open GateSheet

def rows : List ModeRow := [
  cubeModes.m14610,
  cubeModes.m85566,
  cubeModes.m190542,
  cubeModes.m28704,
  cubeModes.m15582,
  cubeModes.m66612,
  cubeModes.m14124,
  cubeModes.m13638,
  cubeModes.m196941,
  cubeModes.m374088,
  cubeModes.m255990,
  cubeModes.m216624,
  cubeModes.m360966,
  cubeModes.m203502,
  cubeModes.m199128,
  cubeModes.m81030,
  cubeModes.m41664,
  cubeModes.m186006,
  cubeModes.m28542,
  cubeModes.m355134,
  cubeModes.m237036,
  cubeModes.m118938,
  cubeModes.m197670,
  cubeModes.m79572,
  cubeModes.m40206,
  cubeModes.m184548,
  cubeModes.m66450,
  cubeModes.m27084,
  cubeModes.m13962,
  cubeModes.m9588,
  cubeModes.m8130,
  cubeModes.m197184,
  cubeModes.m79086,
  cubeModes.m39720,
  cubeModes.m184062,
  cubeModes.m26598,
  cubeModes.m7644,
  cubeModes.m354486,
  cubeModes.m197022,
  cubeModes.m178068,
  cubeModes.m203448,
  cubeModes.m28488,
  cubeModes.m184494,
  cubeModes.m66396,
  cubeModes.m27030,
  cubeModes.m13908,
  cubeModes.m26544,
  cubeModes.m196968]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook14.complete14610,
   cubeBook14.complete85566,
   cubeBook15.complete190542,
   cubeBook15.complete28704,
   cubeBook15.complete15582,
   cubeBook15.complete66612,
   cubeBook15.complete14124,
   cubeBook15.complete13638,
   cubeBook15.complete196941,
   cubeBook15.complete374088,
   cubeBook15.complete255990,
   cubeBook15.complete216624,
   cubeBook15.complete360966,
   cubeBook15.complete203502,
   cubeBook15.complete199128,
   cubeBook15.complete81030,
   cubeBook15.complete41664,
   cubeBook15.complete186006,
   cubeBook15.complete28542,
   cubeBook15.complete355134,
   cubeBook15.complete237036,
   cubeBook15.complete118938,
   cubeBook15.complete197670,
   cubeBook15.complete79572,
   cubeBook15.complete40206,
   cubeBook15.complete184548,
   cubeBook15.complete66450,
   cubeBook15.complete27084,
   cubeBook15.complete13962,
   cubeBook15.complete9588,
   cubeBook15.complete8130,
   cubeBook15.complete197184,
   cubeBook16.complete79086,
   cubeBook16.complete39720,
   cubeBook16.complete184062,
   cubeBook16.complete26598,
   cubeBook16.complete7644,
   cubeBook16.complete354486,
   cubeBook16.complete197022,
   cubeBook16.complete178068,
   cubeBook16.complete203448,
   cubeBook16.complete28488,
   cubeBook16.complete184494,
   cubeBook16.complete66396,
   cubeBook16.complete27030,
   cubeBook16.complete13908,
   cubeBook16.complete26544,
   cubeBook16.complete196968,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans9
