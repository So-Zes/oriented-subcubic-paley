module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1Book3
public import Draft.Core.GateRowsData.prism1Book4

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1ModeSpans2

open GateSheet

def rows : List ModeRow := [
  prism1Modes.m8812,
  prism1Modes.m6706,
  prism1Modes.m2530,
  prism1Modes.m2368,
  prism1Modes.m424,
  prism1Modes.m6688,
  prism1Modes.m2314,
  prism1Modes.m370,
  prism1Modes.m208,
  prism1Modes.m154,
  prism1Modes.m9238,
  prism1Modes.m7780,
  prism1Modes.m3406,
  prism1Modes.m9076,
  prism1Modes.m1057,
  prism1Modes.m7618,
  prism1Modes.m3244,
  prism1Modes.m1786,
  prism1Modes.m2758,
  prism1Modes.m1300,
  prism1Modes.m7456,
  prism1Modes.m1624,
  prism1Modes.m1138,
  prism1Modes.m6835,
  prism1Modes.m13396,
  prism1Modes.m9022,
  prism1Modes.m7564,
  prism1Modes.m3190,
  prism1Modes.m7078,
  prism1Modes.m2704,
  prism1Modes.m13234,
  prism1Modes.m7402,
  prism1Modes.m1570,
  prism1Modes.m6916,
  prism1Modes.m1084,
  prism1Modes.m598,
  prism1Modes.m13180,
  prism1Modes.m7348,
  prism1Modes.m6862,
  prism1Modes.m2686,
  prism1Modes.m2524,
  prism1Modes.m1066,
  prism1Modes.m580,
  prism1Modes.m904,
  prism1Modes.m418,
  prism1Modes.m6844,
  prism1Modes.m2470,
  prism1Modes.m526]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[5]!) = true := by decide +kernel

theorem spans : SpanList models[5]! rows :=
  ⟨prism1Book3.complete8812,
   prism1Book3.complete6706,
   prism1Book3.complete2530,
   prism1Book3.complete2368,
   prism1Book3.complete424,
   prism1Book3.complete6688,
   prism1Book3.complete2314,
   prism1Book3.complete370,
   prism1Book3.complete208,
   prism1Book3.complete154,
   prism1Book3.complete9238,
   prism1Book3.complete7780,
   prism1Book3.complete3406,
   prism1Book3.complete9076,
   prism1Book3.complete1057,
   prism1Book3.complete7618,
   prism1Book3.complete3244,
   prism1Book3.complete1786,
   prism1Book3.complete2758,
   prism1Book3.complete1300,
   prism1Book3.complete7456,
   prism1Book3.complete1624,
   prism1Book4.complete1138,
   prism1Book4.complete6835,
   prism1Book4.complete13396,
   prism1Book4.complete9022,
   prism1Book4.complete7564,
   prism1Book4.complete3190,
   prism1Book4.complete7078,
   prism1Book4.complete2704,
   prism1Book4.complete13234,
   prism1Book4.complete7402,
   prism1Book4.complete1570,
   prism1Book4.complete6916,
   prism1Book4.complete1084,
   prism1Book4.complete598,
   prism1Book4.complete13180,
   prism1Book4.complete7348,
   prism1Book4.complete6862,
   prism1Book4.complete2686,
   prism1Book4.complete2524,
   prism1Book4.complete1066,
   prism1Book4.complete580,
   prism1Book4.complete904,
   prism1Book4.complete418,
   prism1Book4.complete6844,
   prism1Book4.complete2470,
   prism1Book4.complete526,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[5]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1ModeSpans2
