module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism0Book3
public import Draft.Core.GateRowsData.prism0Book4

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism0ModeSpans2

open GateSheet

def rows : List ModeRow := [
  prism0Modes.m8812,
  prism0Modes.m6706,
  prism0Modes.m2530,
  prism0Modes.m2368,
  prism0Modes.m424,
  prism0Modes.m6688,
  prism0Modes.m2314,
  prism0Modes.m370,
  prism0Modes.m208,
  prism0Modes.m154,
  prism0Modes.m9238,
  prism0Modes.m7780,
  prism0Modes.m3406,
  prism0Modes.m9076,
  prism0Modes.m1057,
  prism0Modes.m7618,
  prism0Modes.m3244,
  prism0Modes.m1786,
  prism0Modes.m2758,
  prism0Modes.m1300,
  prism0Modes.m7456,
  prism0Modes.m1624,
  prism0Modes.m1138,
  prism0Modes.m6835,
  prism0Modes.m13396,
  prism0Modes.m9022,
  prism0Modes.m7564,
  prism0Modes.m3190,
  prism0Modes.m7078,
  prism0Modes.m2704,
  prism0Modes.m13234,
  prism0Modes.m7402,
  prism0Modes.m1570,
  prism0Modes.m6916,
  prism0Modes.m1084,
  prism0Modes.m598,
  prism0Modes.m13180,
  prism0Modes.m7348,
  prism0Modes.m6862,
  prism0Modes.m2686,
  prism0Modes.m2524,
  prism0Modes.m1066,
  prism0Modes.m580,
  prism0Modes.m904,
  prism0Modes.m418,
  prism0Modes.m6844,
  prism0Modes.m2470,
  prism0Modes.m526]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[4]!) = true := by decide +kernel

theorem spans : SpanList models[4]! rows :=
  ⟨prism0Book3.complete8812,
   prism0Book3.complete6706,
   prism0Book3.complete2530,
   prism0Book3.complete2368,
   prism0Book3.complete424,
   prism0Book3.complete6688,
   prism0Book3.complete2314,
   prism0Book3.complete370,
   prism0Book3.complete208,
   prism0Book3.complete154,
   prism0Book3.complete9238,
   prism0Book3.complete7780,
   prism0Book3.complete3406,
   prism0Book3.complete9076,
   prism0Book3.complete1057,
   prism0Book3.complete7618,
   prism0Book3.complete3244,
   prism0Book3.complete1786,
   prism0Book3.complete2758,
   prism0Book3.complete1300,
   prism0Book3.complete7456,
   prism0Book3.complete1624,
   prism0Book4.complete1138,
   prism0Book4.complete6835,
   prism0Book4.complete13396,
   prism0Book4.complete9022,
   prism0Book4.complete7564,
   prism0Book4.complete3190,
   prism0Book4.complete7078,
   prism0Book4.complete2704,
   prism0Book4.complete13234,
   prism0Book4.complete7402,
   prism0Book4.complete1570,
   prism0Book4.complete6916,
   prism0Book4.complete1084,
   prism0Book4.complete598,
   prism0Book4.complete13180,
   prism0Book4.complete7348,
   prism0Book4.complete6862,
   prism0Book4.complete2686,
   prism0Book4.complete2524,
   prism0Book4.complete1066,
   prism0Book4.complete580,
   prism0Book4.complete904,
   prism0Book4.complete418,
   prism0Book4.complete6844,
   prism0Book4.complete2470,
   prism0Book4.complete526,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[4]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism0ModeSpans2
