module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4RevBook3
public import Draft.Core.GateRowsData.doubleK4RevBook4

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4RevModeSpans2

open GateSheet

def rows : List ModeRow := [
  doubleK4RevModes.m7132,
  doubleK4RevModes.m2758,
  doubleK4RevModes.m1300,
  doubleK4RevModes.m65776,
  doubleK4RevModes.m26410,
  doubleK4RevModes.m13288,
  doubleK4RevModes.m6970,
  doubleK4RevModes.m2596,
  doubleK4RevModes.m1138,
  doubleK4RevModes.m183982,
  doubleK4RevModes.m65884,
  doubleK4RevModes.m61510,
  doubleK4RevModes.m22144,
  doubleK4RevModes.m9022,
  doubleK4RevModes.m60052,
  doubleK4RevModes.m2704,
  doubleK4RevModes.m65722,
  doubleK4RevModes.m26356,
  doubleK4RevModes.m13234,
  doubleK4RevModes.m6916,
  doubleK4RevModes.m2542,
  doubleK4RevModes.m1084,
  doubleK4RevModes.m6754,
  doubleK4RevModes.m65668,
  doubleK4RevModes.m2488,
  doubleK4RevModes.m6700,
  doubleK4RevModes.m59548,
  doubleK4RevModes.m20182,
  doubleK4RevModes.m7060,
  doubleK4RevModes.m59386,
  doubleK4RevModes.m20020,
  doubleK4RevModes.m6898,
  doubleK4RevModes.m580,
  doubleK4RevModes.m59332,
  doubleK4RevModes.m19966,
  doubleK4RevModes.m6844,
  doubleK4RevModes.m526,
  doubleK4RevModes.m59542,
  doubleK4RevModes.m59380,
  doubleK4RevModes.m20014,
  doubleK4RevModes.m6892,
  doubleK4RevModes.m574,
  doubleK4RevModes.m59326,
  doubleK4RevModes.m184196,
  doubleK4RevModes.m22358,
  doubleK4RevModes.m60266,
  doubleK4RevModes.m184034,
  doubleK4RevModes.m26570]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[12]!) = true := by decide +kernel

theorem spans : SpanList models[12]! rows :=
  ⟨doubleK4RevBook3.complete7132,
   doubleK4RevBook3.complete2758,
   doubleK4RevBook3.complete1300,
   doubleK4RevBook3.complete65776,
   doubleK4RevBook3.complete26410,
   doubleK4RevBook3.complete13288,
   doubleK4RevBook3.complete6970,
   doubleK4RevBook3.complete2596,
   doubleK4RevBook3.complete1138,
   doubleK4RevBook3.complete183982,
   doubleK4RevBook3.complete65884,
   doubleK4RevBook3.complete61510,
   doubleK4RevBook3.complete22144,
   doubleK4RevBook3.complete9022,
   doubleK4RevBook3.complete60052,
   doubleK4RevBook3.complete2704,
   doubleK4RevBook3.complete65722,
   doubleK4RevBook3.complete26356,
   doubleK4RevBook3.complete13234,
   doubleK4RevBook3.complete6916,
   doubleK4RevBook3.complete2542,
   doubleK4RevBook3.complete1084,
   doubleK4RevBook4.complete6754,
   doubleK4RevBook4.complete65668,
   doubleK4RevBook4.complete2488,
   doubleK4RevBook4.complete6700,
   doubleK4RevBook4.complete59548,
   doubleK4RevBook4.complete20182,
   doubleK4RevBook4.complete7060,
   doubleK4RevBook4.complete59386,
   doubleK4RevBook4.complete20020,
   doubleK4RevBook4.complete6898,
   doubleK4RevBook4.complete580,
   doubleK4RevBook4.complete59332,
   doubleK4RevBook4.complete19966,
   doubleK4RevBook4.complete6844,
   doubleK4RevBook4.complete526,
   doubleK4RevBook4.complete59542,
   doubleK4RevBook4.complete59380,
   doubleK4RevBook4.complete20014,
   doubleK4RevBook4.complete6892,
   doubleK4RevBook4.complete574,
   doubleK4RevBook4.complete59326,
   doubleK4RevBook4.complete184196,
   doubleK4RevBook4.complete22358,
   doubleK4RevBook4.complete60266,
   doubleK4RevBook4.complete184034,
   doubleK4RevBook4.complete26570,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[12]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4RevModeSpans2
