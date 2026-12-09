module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism0Book0
public import Draft.Core.GateRowsData.prism0Book1

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism0ModeSpans0

open GateSheet

def rows : List ModeRow := [
  prism0Modes.m4716,
  prism0Modes.m3258,
  prism0Modes.m3096,
  prism0Modes.m9036,
  prism0Modes.m4662,
  prism0Modes.m8874,
  prism0Modes.m7416,
  prism0Modes.m3042,
  prism0Modes.m2556,
  prism0Modes.m936,
  prism0Modes.m8820,
  prism0Modes.m6714,
  prism0Modes.m4872,
  prism0Modes.m3414,
  prism0Modes.m4710,
  prism0Modes.m3252,
  prism0Modes.m1794,
  prism0Modes.m3090,
  prism0Modes.m1632,
  prism0Modes.m2469,
  prism0Modes.m9030,
  prism0Modes.m4656,
  prism0Modes.m7572,
  prism0Modes.m3198,
  prism0Modes.m2712,
  prism0Modes.m8868,
  prism0Modes.m849,
  prism0Modes.m7410,
  prism0Modes.m3036,
  prism0Modes.m1578,
  prism0Modes.m2550,
  prism0Modes.m1092,
  prism0Modes.m930,
  prism0Modes.m8814,
  prism0Modes.m7356,
  prism0Modes.m2982,
  prism0Modes.m6870,
  prism0Modes.m2496,
  prism0Modes.m6708,
  prism0Modes.m876,
  prism0Modes.m390,
  prism0Modes.m2478,
  prism0Modes.m2316,
  prism0Modes.m858,
  prism0Modes.m372,
  prism0Modes.m210,
  prism0Modes.m2262,
  prism0Modes.m318]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[4]!) = true := by decide +kernel

theorem spans : SpanList models[4]! rows :=
  ⟨prism0Book0.complete4716,
   prism0Book0.complete3258,
   prism0Book0.complete3096,
   prism0Book0.complete9036,
   prism0Book0.complete4662,
   prism0Book0.complete8874,
   prism0Book0.complete7416,
   prism0Book0.complete3042,
   prism0Book0.complete2556,
   prism0Book0.complete936,
   prism0Book0.complete8820,
   prism0Book0.complete6714,
   prism0Book0.complete4872,
   prism0Book0.complete3414,
   prism0Book0.complete4710,
   prism0Book0.complete3252,
   prism0Book0.complete1794,
   prism0Book0.complete3090,
   prism0Book0.complete1632,
   prism0Book0.complete2469,
   prism0Book0.complete9030,
   prism0Book0.complete4656,
   prism0Book0.complete7572,
   prism0Book0.complete3198,
   prism0Book0.complete2712,
   prism0Book0.complete8868,
   prism0Book0.complete849,
   prism0Book0.complete7410,
   prism0Book0.complete3036,
   prism0Book1.complete1578,
   prism0Book1.complete2550,
   prism0Book1.complete1092,
   prism0Book1.complete930,
   prism0Book1.complete8814,
   prism0Book1.complete7356,
   prism0Book1.complete2982,
   prism0Book1.complete6870,
   prism0Book1.complete2496,
   prism0Book1.complete6708,
   prism0Book1.complete876,
   prism0Book1.complete390,
   prism0Book1.complete2478,
   prism0Book1.complete2316,
   prism0Book1.complete858,
   prism0Book1.complete372,
   prism0Book1.complete210,
   prism0Book1.complete2262,
   prism0Book1.complete318,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[4]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism0ModeSpans0
