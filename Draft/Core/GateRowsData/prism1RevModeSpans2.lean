module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1RevBook3
public import Draft.Core.GateRowsData.prism1RevBook4

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1RevModeSpans2

open GateSheet

def rows : List ModeRow := [
  prism1RevModes.m8812,
  prism1RevModes.m6706,
  prism1RevModes.m2530,
  prism1RevModes.m2368,
  prism1RevModes.m424,
  prism1RevModes.m6688,
  prism1RevModes.m2314,
  prism1RevModes.m370,
  prism1RevModes.m208,
  prism1RevModes.m154,
  prism1RevModes.m9238,
  prism1RevModes.m7780,
  prism1RevModes.m3406,
  prism1RevModes.m9076,
  prism1RevModes.m1057,
  prism1RevModes.m7618,
  prism1RevModes.m3244,
  prism1RevModes.m1786,
  prism1RevModes.m2758,
  prism1RevModes.m1300,
  prism1RevModes.m7456,
  prism1RevModes.m1624,
  prism1RevModes.m1138,
  prism1RevModes.m6835,
  prism1RevModes.m13396,
  prism1RevModes.m9022,
  prism1RevModes.m7564,
  prism1RevModes.m3190,
  prism1RevModes.m7078,
  prism1RevModes.m2704,
  prism1RevModes.m13234,
  prism1RevModes.m7402,
  prism1RevModes.m1570,
  prism1RevModes.m6916,
  prism1RevModes.m1084,
  prism1RevModes.m598,
  prism1RevModes.m13180,
  prism1RevModes.m7348,
  prism1RevModes.m6862,
  prism1RevModes.m2686,
  prism1RevModes.m2524,
  prism1RevModes.m1066,
  prism1RevModes.m580,
  prism1RevModes.m904,
  prism1RevModes.m418,
  prism1RevModes.m6844,
  prism1RevModes.m2470,
  prism1RevModes.m526]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[11]!) = true := by decide +kernel

theorem spans : SpanList models[11]! rows :=
  ⟨prism1RevBook3.complete8812,
   prism1RevBook3.complete6706,
   prism1RevBook3.complete2530,
   prism1RevBook3.complete2368,
   prism1RevBook3.complete424,
   prism1RevBook3.complete6688,
   prism1RevBook3.complete2314,
   prism1RevBook3.complete370,
   prism1RevBook3.complete208,
   prism1RevBook3.complete154,
   prism1RevBook3.complete9238,
   prism1RevBook3.complete7780,
   prism1RevBook3.complete3406,
   prism1RevBook3.complete9076,
   prism1RevBook3.complete1057,
   prism1RevBook3.complete7618,
   prism1RevBook3.complete3244,
   prism1RevBook3.complete1786,
   prism1RevBook3.complete2758,
   prism1RevBook3.complete1300,
   prism1RevBook3.complete7456,
   prism1RevBook3.complete1624,
   prism1RevBook4.complete1138,
   prism1RevBook4.complete6835,
   prism1RevBook4.complete13396,
   prism1RevBook4.complete9022,
   prism1RevBook4.complete7564,
   prism1RevBook4.complete3190,
   prism1RevBook4.complete7078,
   prism1RevBook4.complete2704,
   prism1RevBook4.complete13234,
   prism1RevBook4.complete7402,
   prism1RevBook4.complete1570,
   prism1RevBook4.complete6916,
   prism1RevBook4.complete1084,
   prism1RevBook4.complete598,
   prism1RevBook4.complete13180,
   prism1RevBook4.complete7348,
   prism1RevBook4.complete6862,
   prism1RevBook4.complete2686,
   prism1RevBook4.complete2524,
   prism1RevBook4.complete1066,
   prism1RevBook4.complete580,
   prism1RevBook4.complete904,
   prism1RevBook4.complete418,
   prism1RevBook4.complete6844,
   prism1RevBook4.complete2470,
   prism1RevBook4.complete526,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[11]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1RevModeSpans2
