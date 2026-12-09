module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4Book1
public import Draft.Core.GateRowsData.doubleK4Book2
public import Draft.Core.GateRowsData.doubleK4Book3

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4ModeSpans1

open GateSheet

def rows : List ModeRow := [
  doubleK4Modes.m26524,
  doubleK4Modes.m13402,
  doubleK4Modes.m61516,
  doubleK4Modes.m22150,
  doubleK4Modes.m9028,
  doubleK4Modes.m60058,
  doubleK4Modes.m20692,
  doubleK4Modes.m7570,
  doubleK4Modes.m7084,
  doubleK4Modes.m2710,
  doubleK4Modes.m1252,
  doubleK4Modes.m65728,
  doubleK4Modes.m26362,
  doubleK4Modes.m13240,
  doubleK4Modes.m6922,
  doubleK4Modes.m2548,
  doubleK4Modes.m1090,
  doubleK4Modes.m6760,
  doubleK4Modes.m65674,
  doubleK4Modes.m26308,
  doubleK4Modes.m13186,
  doubleK4Modes.m6868,
  doubleK4Modes.m2494,
  doubleK4Modes.m1036,
  doubleK4Modes.m6706,
  doubleK4Modes.m20188,
  doubleK4Modes.m20026,
  doubleK4Modes.m59338,
  doubleK4Modes.m19972,
  doubleK4Modes.m6850,
  doubleK4Modes.m532,
  doubleK4Modes.m184198,
  doubleK4Modes.m66100,
  doubleK4Modes.m61726,
  doubleK4Modes.m22360,
  doubleK4Modes.m9238,
  doubleK4Modes.m60268,
  doubleK4Modes.m6889,
  doubleK4Modes.m184036,
  doubleK4Modes.m65938,
  doubleK4Modes.m26572,
  doubleK4Modes.m13450,
  doubleK4Modes.m61564,
  doubleK4Modes.m22198,
  doubleK4Modes.m9076,
  doubleK4Modes.m60106,
  doubleK4Modes.m20740,
  doubleK4Modes.m7618]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[6]!) = true := by decide +kernel

theorem spans : SpanList models[6]! rows :=
  ⟨doubleK4Book1.complete26524,
   doubleK4Book1.complete13402,
   doubleK4Book1.complete61516,
   doubleK4Book1.complete22150,
   doubleK4Book1.complete9028,
   doubleK4Book1.complete60058,
   doubleK4Book1.complete20692,
   doubleK4Book1.complete7570,
   doubleK4Book1.complete7084,
   doubleK4Book1.complete2710,
   doubleK4Book2.complete1252,
   doubleK4Book2.complete65728,
   doubleK4Book2.complete26362,
   doubleK4Book2.complete13240,
   doubleK4Book2.complete6922,
   doubleK4Book2.complete2548,
   doubleK4Book2.complete1090,
   doubleK4Book2.complete6760,
   doubleK4Book2.complete65674,
   doubleK4Book2.complete26308,
   doubleK4Book2.complete13186,
   doubleK4Book2.complete6868,
   doubleK4Book2.complete2494,
   doubleK4Book2.complete1036,
   doubleK4Book2.complete6706,
   doubleK4Book2.complete20188,
   doubleK4Book2.complete20026,
   doubleK4Book2.complete59338,
   doubleK4Book2.complete19972,
   doubleK4Book2.complete6850,
   doubleK4Book2.complete532,
   doubleK4Book2.complete184198,
   doubleK4Book2.complete66100,
   doubleK4Book2.complete61726,
   doubleK4Book2.complete22360,
   doubleK4Book2.complete9238,
   doubleK4Book2.complete60268,
   doubleK4Book2.complete6889,
   doubleK4Book2.complete184036,
   doubleK4Book2.complete65938,
   doubleK4Book3.complete26572,
   doubleK4Book3.complete13450,
   doubleK4Book3.complete61564,
   doubleK4Book3.complete22198,
   doubleK4Book3.complete9076,
   doubleK4Book3.complete60106,
   doubleK4Book3.complete20740,
   doubleK4Book3.complete7618,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[6]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4ModeSpans1
