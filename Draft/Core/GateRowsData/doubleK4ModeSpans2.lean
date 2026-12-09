module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4Book3
public import Draft.Core.GateRowsData.doubleK4Book4

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4ModeSpans2

open GateSheet

def rows : List ModeRow := [
  doubleK4Modes.m7132,
  doubleK4Modes.m2758,
  doubleK4Modes.m1300,
  doubleK4Modes.m65776,
  doubleK4Modes.m26410,
  doubleK4Modes.m13288,
  doubleK4Modes.m6970,
  doubleK4Modes.m2596,
  doubleK4Modes.m1138,
  doubleK4Modes.m183982,
  doubleK4Modes.m65884,
  doubleK4Modes.m61510,
  doubleK4Modes.m22144,
  doubleK4Modes.m9022,
  doubleK4Modes.m60052,
  doubleK4Modes.m2704,
  doubleK4Modes.m65722,
  doubleK4Modes.m26356,
  doubleK4Modes.m13234,
  doubleK4Modes.m6916,
  doubleK4Modes.m2542,
  doubleK4Modes.m1084,
  doubleK4Modes.m6754,
  doubleK4Modes.m65668,
  doubleK4Modes.m2488,
  doubleK4Modes.m6700,
  doubleK4Modes.m59548,
  doubleK4Modes.m20182,
  doubleK4Modes.m7060,
  doubleK4Modes.m59386,
  doubleK4Modes.m20020,
  doubleK4Modes.m6898,
  doubleK4Modes.m580,
  doubleK4Modes.m59332,
  doubleK4Modes.m19966,
  doubleK4Modes.m6844,
  doubleK4Modes.m526,
  doubleK4Modes.m59542,
  doubleK4Modes.m59380,
  doubleK4Modes.m20014,
  doubleK4Modes.m6892,
  doubleK4Modes.m574,
  doubleK4Modes.m59326,
  doubleK4Modes.m184196,
  doubleK4Modes.m22358,
  doubleK4Modes.m60266,
  doubleK4Modes.m184034,
  doubleK4Modes.m26570]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[6]!) = true := by decide +kernel

theorem spans : SpanList models[6]! rows :=
  ⟨doubleK4Book3.complete7132,
   doubleK4Book3.complete2758,
   doubleK4Book3.complete1300,
   doubleK4Book3.complete65776,
   doubleK4Book3.complete26410,
   doubleK4Book3.complete13288,
   doubleK4Book3.complete6970,
   doubleK4Book3.complete2596,
   doubleK4Book3.complete1138,
   doubleK4Book3.complete183982,
   doubleK4Book3.complete65884,
   doubleK4Book3.complete61510,
   doubleK4Book3.complete22144,
   doubleK4Book3.complete9022,
   doubleK4Book3.complete60052,
   doubleK4Book3.complete2704,
   doubleK4Book3.complete65722,
   doubleK4Book3.complete26356,
   doubleK4Book3.complete13234,
   doubleK4Book3.complete6916,
   doubleK4Book3.complete2542,
   doubleK4Book3.complete1084,
   doubleK4Book4.complete6754,
   doubleK4Book4.complete65668,
   doubleK4Book4.complete2488,
   doubleK4Book4.complete6700,
   doubleK4Book4.complete59548,
   doubleK4Book4.complete20182,
   doubleK4Book4.complete7060,
   doubleK4Book4.complete59386,
   doubleK4Book4.complete20020,
   doubleK4Book4.complete6898,
   doubleK4Book4.complete580,
   doubleK4Book4.complete59332,
   doubleK4Book4.complete19966,
   doubleK4Book4.complete6844,
   doubleK4Book4.complete526,
   doubleK4Book4.complete59542,
   doubleK4Book4.complete59380,
   doubleK4Book4.complete20014,
   doubleK4Book4.complete6892,
   doubleK4Book4.complete574,
   doubleK4Book4.complete59326,
   doubleK4Book4.complete184196,
   doubleK4Book4.complete22358,
   doubleK4Book4.complete60266,
   doubleK4Book4.complete184034,
   doubleK4Book4.complete26570,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[6]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4ModeSpans2
