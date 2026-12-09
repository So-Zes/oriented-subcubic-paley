module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4RevBook1
public import Draft.Core.GateRowsData.doubleK4RevBook2
public import Draft.Core.GateRowsData.doubleK4RevBook3

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4RevModeSpans1

open GateSheet

def rows : List ModeRow := [
  doubleK4RevModes.m26524,
  doubleK4RevModes.m13402,
  doubleK4RevModes.m61516,
  doubleK4RevModes.m22150,
  doubleK4RevModes.m9028,
  doubleK4RevModes.m60058,
  doubleK4RevModes.m20692,
  doubleK4RevModes.m7570,
  doubleK4RevModes.m7084,
  doubleK4RevModes.m2710,
  doubleK4RevModes.m1252,
  doubleK4RevModes.m65728,
  doubleK4RevModes.m26362,
  doubleK4RevModes.m13240,
  doubleK4RevModes.m6922,
  doubleK4RevModes.m2548,
  doubleK4RevModes.m1090,
  doubleK4RevModes.m6760,
  doubleK4RevModes.m65674,
  doubleK4RevModes.m26308,
  doubleK4RevModes.m13186,
  doubleK4RevModes.m6868,
  doubleK4RevModes.m2494,
  doubleK4RevModes.m1036,
  doubleK4RevModes.m6706,
  doubleK4RevModes.m20188,
  doubleK4RevModes.m20026,
  doubleK4RevModes.m59338,
  doubleK4RevModes.m19972,
  doubleK4RevModes.m6850,
  doubleK4RevModes.m532,
  doubleK4RevModes.m184198,
  doubleK4RevModes.m66100,
  doubleK4RevModes.m61726,
  doubleK4RevModes.m22360,
  doubleK4RevModes.m9238,
  doubleK4RevModes.m60268,
  doubleK4RevModes.m6889,
  doubleK4RevModes.m184036,
  doubleK4RevModes.m65938,
  doubleK4RevModes.m26572,
  doubleK4RevModes.m13450,
  doubleK4RevModes.m61564,
  doubleK4RevModes.m22198,
  doubleK4RevModes.m9076,
  doubleK4RevModes.m60106,
  doubleK4RevModes.m20740,
  doubleK4RevModes.m7618]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[12]!) = true := by decide +kernel

theorem spans : SpanList models[12]! rows :=
  ⟨doubleK4RevBook1.complete26524,
   doubleK4RevBook1.complete13402,
   doubleK4RevBook1.complete61516,
   doubleK4RevBook1.complete22150,
   doubleK4RevBook1.complete9028,
   doubleK4RevBook1.complete60058,
   doubleK4RevBook1.complete20692,
   doubleK4RevBook1.complete7570,
   doubleK4RevBook1.complete7084,
   doubleK4RevBook1.complete2710,
   doubleK4RevBook2.complete1252,
   doubleK4RevBook2.complete65728,
   doubleK4RevBook2.complete26362,
   doubleK4RevBook2.complete13240,
   doubleK4RevBook2.complete6922,
   doubleK4RevBook2.complete2548,
   doubleK4RevBook2.complete1090,
   doubleK4RevBook2.complete6760,
   doubleK4RevBook2.complete65674,
   doubleK4RevBook2.complete26308,
   doubleK4RevBook2.complete13186,
   doubleK4RevBook2.complete6868,
   doubleK4RevBook2.complete2494,
   doubleK4RevBook2.complete1036,
   doubleK4RevBook2.complete6706,
   doubleK4RevBook2.complete20188,
   doubleK4RevBook2.complete20026,
   doubleK4RevBook2.complete59338,
   doubleK4RevBook2.complete19972,
   doubleK4RevBook2.complete6850,
   doubleK4RevBook2.complete532,
   doubleK4RevBook2.complete184198,
   doubleK4RevBook2.complete66100,
   doubleK4RevBook2.complete61726,
   doubleK4RevBook2.complete22360,
   doubleK4RevBook2.complete9238,
   doubleK4RevBook2.complete60268,
   doubleK4RevBook2.complete6889,
   doubleK4RevBook2.complete184036,
   doubleK4RevBook2.complete65938,
   doubleK4RevBook3.complete26572,
   doubleK4RevBook3.complete13450,
   doubleK4RevBook3.complete61564,
   doubleK4RevBook3.complete22198,
   doubleK4RevBook3.complete9076,
   doubleK4RevBook3.complete60106,
   doubleK4RevBook3.complete20740,
   doubleK4RevBook3.complete7618,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[12]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4RevModeSpans1
