module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1RevBook0
public import Draft.Core.GateRowsData.prism1RevBook1

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1RevModeSpans0

open GateSheet

def rows : List ModeRow := [
  prism1RevModes.m4716,
  prism1RevModes.m3258,
  prism1RevModes.m3096,
  prism1RevModes.m9036,
  prism1RevModes.m4662,
  prism1RevModes.m8874,
  prism1RevModes.m7416,
  prism1RevModes.m3042,
  prism1RevModes.m2556,
  prism1RevModes.m936,
  prism1RevModes.m8820,
  prism1RevModes.m6714,
  prism1RevModes.m4872,
  prism1RevModes.m3414,
  prism1RevModes.m4710,
  prism1RevModes.m3252,
  prism1RevModes.m1794,
  prism1RevModes.m3090,
  prism1RevModes.m1632,
  prism1RevModes.m2469,
  prism1RevModes.m9030,
  prism1RevModes.m4656,
  prism1RevModes.m7572,
  prism1RevModes.m3198,
  prism1RevModes.m2712,
  prism1RevModes.m8868,
  prism1RevModes.m849,
  prism1RevModes.m7410,
  prism1RevModes.m3036,
  prism1RevModes.m1578,
  prism1RevModes.m2550,
  prism1RevModes.m1092,
  prism1RevModes.m930,
  prism1RevModes.m8814,
  prism1RevModes.m7356,
  prism1RevModes.m2982,
  prism1RevModes.m6870,
  prism1RevModes.m2496,
  prism1RevModes.m6708,
  prism1RevModes.m876,
  prism1RevModes.m390,
  prism1RevModes.m2478,
  prism1RevModes.m2316,
  prism1RevModes.m858,
  prism1RevModes.m372,
  prism1RevModes.m210,
  prism1RevModes.m2262,
  prism1RevModes.m318]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[11]!) = true := by decide +kernel

theorem spans : SpanList models[11]! rows :=
  ⟨prism1RevBook0.complete4716,
   prism1RevBook0.complete3258,
   prism1RevBook0.complete3096,
   prism1RevBook0.complete9036,
   prism1RevBook0.complete4662,
   prism1RevBook0.complete8874,
   prism1RevBook0.complete7416,
   prism1RevBook0.complete3042,
   prism1RevBook0.complete2556,
   prism1RevBook0.complete936,
   prism1RevBook0.complete8820,
   prism1RevBook0.complete6714,
   prism1RevBook0.complete4872,
   prism1RevBook0.complete3414,
   prism1RevBook0.complete4710,
   prism1RevBook0.complete3252,
   prism1RevBook0.complete1794,
   prism1RevBook0.complete3090,
   prism1RevBook0.complete1632,
   prism1RevBook0.complete2469,
   prism1RevBook0.complete9030,
   prism1RevBook0.complete4656,
   prism1RevBook0.complete7572,
   prism1RevBook0.complete3198,
   prism1RevBook0.complete2712,
   prism1RevBook0.complete8868,
   prism1RevBook0.complete849,
   prism1RevBook0.complete7410,
   prism1RevBook0.complete3036,
   prism1RevBook1.complete1578,
   prism1RevBook1.complete2550,
   prism1RevBook1.complete1092,
   prism1RevBook1.complete930,
   prism1RevBook1.complete8814,
   prism1RevBook1.complete7356,
   prism1RevBook1.complete2982,
   prism1RevBook1.complete6870,
   prism1RevBook1.complete2496,
   prism1RevBook1.complete6708,
   prism1RevBook1.complete876,
   prism1RevBook1.complete390,
   prism1RevBook1.complete2478,
   prism1RevBook1.complete2316,
   prism1RevBook1.complete858,
   prism1RevBook1.complete372,
   prism1RevBook1.complete210,
   prism1RevBook1.complete2262,
   prism1RevBook1.complete318,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[11]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1RevModeSpans0
