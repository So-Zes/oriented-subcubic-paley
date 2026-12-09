module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1Book0
public import Draft.Core.GateRowsData.prism1Book1

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1ModeSpans0

open GateSheet

def rows : List ModeRow := [
  prism1Modes.m4716,
  prism1Modes.m3258,
  prism1Modes.m3096,
  prism1Modes.m9036,
  prism1Modes.m4662,
  prism1Modes.m8874,
  prism1Modes.m7416,
  prism1Modes.m3042,
  prism1Modes.m2556,
  prism1Modes.m936,
  prism1Modes.m8820,
  prism1Modes.m6714,
  prism1Modes.m4872,
  prism1Modes.m3414,
  prism1Modes.m4710,
  prism1Modes.m3252,
  prism1Modes.m1794,
  prism1Modes.m3090,
  prism1Modes.m1632,
  prism1Modes.m2469,
  prism1Modes.m9030,
  prism1Modes.m4656,
  prism1Modes.m7572,
  prism1Modes.m3198,
  prism1Modes.m2712,
  prism1Modes.m8868,
  prism1Modes.m849,
  prism1Modes.m7410,
  prism1Modes.m3036,
  prism1Modes.m1578,
  prism1Modes.m2550,
  prism1Modes.m1092,
  prism1Modes.m930,
  prism1Modes.m8814,
  prism1Modes.m7356,
  prism1Modes.m2982,
  prism1Modes.m6870,
  prism1Modes.m2496,
  prism1Modes.m6708,
  prism1Modes.m876,
  prism1Modes.m390,
  prism1Modes.m2478,
  prism1Modes.m2316,
  prism1Modes.m858,
  prism1Modes.m372,
  prism1Modes.m210,
  prism1Modes.m2262,
  prism1Modes.m318]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[5]!) = true := by decide +kernel

theorem spans : SpanList models[5]! rows :=
  ⟨prism1Book0.complete4716,
   prism1Book0.complete3258,
   prism1Book0.complete3096,
   prism1Book0.complete9036,
   prism1Book0.complete4662,
   prism1Book0.complete8874,
   prism1Book0.complete7416,
   prism1Book0.complete3042,
   prism1Book0.complete2556,
   prism1Book0.complete936,
   prism1Book0.complete8820,
   prism1Book0.complete6714,
   prism1Book0.complete4872,
   prism1Book0.complete3414,
   prism1Book0.complete4710,
   prism1Book0.complete3252,
   prism1Book0.complete1794,
   prism1Book0.complete3090,
   prism1Book0.complete1632,
   prism1Book0.complete2469,
   prism1Book0.complete9030,
   prism1Book0.complete4656,
   prism1Book0.complete7572,
   prism1Book0.complete3198,
   prism1Book0.complete2712,
   prism1Book0.complete8868,
   prism1Book0.complete849,
   prism1Book0.complete7410,
   prism1Book0.complete3036,
   prism1Book1.complete1578,
   prism1Book1.complete2550,
   prism1Book1.complete1092,
   prism1Book1.complete930,
   prism1Book1.complete8814,
   prism1Book1.complete7356,
   prism1Book1.complete2982,
   prism1Book1.complete6870,
   prism1Book1.complete2496,
   prism1Book1.complete6708,
   prism1Book1.complete876,
   prism1Book1.complete390,
   prism1Book1.complete2478,
   prism1Book1.complete2316,
   prism1Book1.complete858,
   prism1Book1.complete372,
   prism1Book1.complete210,
   prism1Book1.complete2262,
   prism1Book1.complete318,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[5]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1ModeSpans0
