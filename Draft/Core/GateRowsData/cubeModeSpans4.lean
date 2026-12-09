module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook6
public import Draft.Core.GateRowsData.cubeBook7
public import Draft.Core.GateRowsData.cubeBook8

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans4

open GateSheet

def rows : List ModeRow := [
  cubeModes.m79740,
  cubeModes.m184716,
  cubeModes.m66618,
  cubeModes.m27252,
  cubeModes.m14130,
  cubeModes.m9756,
  cubeModes.m79254,
  cubeModes.m184230,
  cubeModes.m66132,
  cubeModes.m26766,
  cubeModes.m13644,
  cubeModes.m374094,
  cubeModes.m199134,
  cubeModes.m24174,
  cubeModes.m177993,
  cubeModes.m355140,
  cubeModes.m237042,
  cubeModes.m197676,
  cubeModes.m184554,
  cubeModes.m180180,
  cubeModes.m62082,
  cubeModes.m22716,
  cubeModes.m9594,
  cubeModes.m178722,
  cubeModes.m60624,
  cubeModes.m21258,
  cubeModes.m8136,
  cubeModes.m354654,
  cubeModes.m236556,
  cubeModes.m197190,
  cubeModes.m79092,
  cubeModes.m39726,
  cubeModes.m184068,
  cubeModes.m26604,
  cubeModes.m22230,
  cubeModes.m178236,
  cubeModes.m60138,
  cubeModes.m20772,
  cubeModes.m7650,
  cubeModes.m20286,
  cubeModes.m178074,
  cubeModes.m374040,
  cubeModes.m255942,
  cubeModes.m216576,
  cubeModes.m360918,
  cubeModes.m203454,
  cubeModes.m199080,
  cubeModes.m80982]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook6.complete79740,
   cubeBook6.complete184716,
   cubeBook6.complete66618,
   cubeBook6.complete27252,
   cubeBook6.complete14130,
   cubeBook6.complete9756,
   cubeBook6.complete79254,
   cubeBook6.complete184230,
   cubeBook6.complete66132,
   cubeBook7.complete26766,
   cubeBook7.complete13644,
   cubeBook7.complete374094,
   cubeBook7.complete199134,
   cubeBook7.complete24174,
   cubeBook7.complete177993,
   cubeBook7.complete355140,
   cubeBook7.complete237042,
   cubeBook7.complete197676,
   cubeBook7.complete184554,
   cubeBook7.complete180180,
   cubeBook7.complete62082,
   cubeBook7.complete22716,
   cubeBook7.complete9594,
   cubeBook7.complete178722,
   cubeBook7.complete60624,
   cubeBook7.complete21258,
   cubeBook7.complete8136,
   cubeBook7.complete354654,
   cubeBook7.complete236556,
   cubeBook7.complete197190,
   cubeBook7.complete79092,
   cubeBook7.complete39726,
   cubeBook7.complete184068,
   cubeBook7.complete26604,
   cubeBook7.complete22230,
   cubeBook7.complete178236,
   cubeBook7.complete60138,
   cubeBook7.complete20772,
   cubeBook7.complete7650,
   cubeBook8.complete20286,
   cubeBook8.complete178074,
   cubeBook8.complete374040,
   cubeBook8.complete255942,
   cubeBook8.complete216576,
   cubeBook8.complete360918,
   cubeBook8.complete203454,
   cubeBook8.complete199080,
   cubeBook8.complete80982,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans4
