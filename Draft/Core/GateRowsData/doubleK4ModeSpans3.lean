module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4Book4
public import Draft.Core.GateRowsData.doubleK4Book5
public import Draft.Core.GateRowsData.doubleK4Book6

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4ModeSpans3

open GateSheet

def rows : List ModeRow := [
  doubleK4Modes.m22196,
  doubleK4Modes.m60104,
  doubleK4Modes.m20738,
  doubleK4Modes.m7616,
  doubleK4Modes.m1298,
  doubleK4Modes.m26408,
  doubleK4Modes.m1136,
  doubleK4Modes.m183980,
  doubleK4Modes.m65882,
  doubleK4Modes.m61508,
  doubleK4Modes.m22142,
  doubleK4Modes.m9020,
  doubleK4Modes.m60050,
  doubleK4Modes.m2702,
  doubleK4Modes.m65720,
  doubleK4Modes.m26354,
  doubleK4Modes.m13232,
  doubleK4Modes.m6914,
  doubleK4Modes.m2540,
  doubleK4Modes.m1082,
  doubleK4Modes.m6752,
  doubleK4Modes.m65666,
  doubleK4Modes.m2486,
  doubleK4Modes.m6698,
  doubleK4Modes.m20180,
  doubleK4Modes.m20018,
  doubleK4Modes.m578,
  doubleK4Modes.m59330,
  doubleK4Modes.m19964,
  doubleK4Modes.m6842,
  doubleK4Modes.m524,
  doubleK4Modes.m362,
  doubleK4Modes.m308,
  doubleK4Modes.m59540,
  doubleK4Modes.m59378,
  doubleK4Modes.m20012,
  doubleK4Modes.m6890,
  doubleK4Modes.m572,
  doubleK4Modes.m410,
  doubleK4Modes.m59324,
  doubleK4Modes.m518,
  doubleK4Modes.m356]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[6]!) = true := by decide +kernel

theorem spans : SpanList models[6]! rows :=
  ⟨doubleK4Book4.complete22196,
   doubleK4Book4.complete60104,
   doubleK4Book4.complete20738,
   doubleK4Book4.complete7616,
   doubleK4Book5.complete1298,
   doubleK4Book5.complete26408,
   doubleK4Book5.complete1136,
   doubleK4Book5.complete183980,
   doubleK4Book5.complete65882,
   doubleK4Book5.complete61508,
   doubleK4Book5.complete22142,
   doubleK4Book5.complete9020,
   doubleK4Book5.complete60050,
   doubleK4Book5.complete2702,
   doubleK4Book5.complete65720,
   doubleK4Book5.complete26354,
   doubleK4Book5.complete13232,
   doubleK4Book5.complete6914,
   doubleK4Book5.complete2540,
   doubleK4Book5.complete1082,
   doubleK4Book5.complete6752,
   doubleK4Book5.complete65666,
   doubleK4Book5.complete2486,
   doubleK4Book5.complete6698,
   doubleK4Book5.complete20180,
   doubleK4Book5.complete20018,
   doubleK4Book5.complete578,
   doubleK4Book5.complete59330,
   doubleK4Book5.complete19964,
   doubleK4Book5.complete6842,
   doubleK4Book5.complete524,
   doubleK4Book5.complete362,
   doubleK4Book5.complete308,
   doubleK4Book5.complete59540,
   doubleK4Book6.complete59378,
   doubleK4Book6.complete20012,
   doubleK4Book6.complete6890,
   doubleK4Book6.complete572,
   doubleK4Book6.complete410,
   doubleK4Book6.complete59324,
   doubleK4Book6.complete518,
   doubleK4Book6.complete356,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[6]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4ModeSpans3
