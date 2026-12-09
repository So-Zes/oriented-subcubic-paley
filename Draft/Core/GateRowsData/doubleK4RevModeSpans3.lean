module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4RevBook4
public import Draft.Core.GateRowsData.doubleK4RevBook5
public import Draft.Core.GateRowsData.doubleK4RevBook6

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4RevModeSpans3

open GateSheet

def rows : List ModeRow := [
  doubleK4RevModes.m22196,
  doubleK4RevModes.m60104,
  doubleK4RevModes.m20738,
  doubleK4RevModes.m7616,
  doubleK4RevModes.m1298,
  doubleK4RevModes.m26408,
  doubleK4RevModes.m1136,
  doubleK4RevModes.m183980,
  doubleK4RevModes.m65882,
  doubleK4RevModes.m61508,
  doubleK4RevModes.m22142,
  doubleK4RevModes.m9020,
  doubleK4RevModes.m60050,
  doubleK4RevModes.m2702,
  doubleK4RevModes.m65720,
  doubleK4RevModes.m26354,
  doubleK4RevModes.m13232,
  doubleK4RevModes.m6914,
  doubleK4RevModes.m2540,
  doubleK4RevModes.m1082,
  doubleK4RevModes.m6752,
  doubleK4RevModes.m65666,
  doubleK4RevModes.m2486,
  doubleK4RevModes.m6698,
  doubleK4RevModes.m20180,
  doubleK4RevModes.m20018,
  doubleK4RevModes.m578,
  doubleK4RevModes.m59330,
  doubleK4RevModes.m19964,
  doubleK4RevModes.m6842,
  doubleK4RevModes.m524,
  doubleK4RevModes.m362,
  doubleK4RevModes.m308,
  doubleK4RevModes.m59540,
  doubleK4RevModes.m59378,
  doubleK4RevModes.m20012,
  doubleK4RevModes.m6890,
  doubleK4RevModes.m572,
  doubleK4RevModes.m410,
  doubleK4RevModes.m59324,
  doubleK4RevModes.m518,
  doubleK4RevModes.m356]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[12]!) = true := by decide +kernel

theorem spans : SpanList models[12]! rows :=
  ⟨doubleK4RevBook4.complete22196,
   doubleK4RevBook4.complete60104,
   doubleK4RevBook4.complete20738,
   doubleK4RevBook4.complete7616,
   doubleK4RevBook5.complete1298,
   doubleK4RevBook5.complete26408,
   doubleK4RevBook5.complete1136,
   doubleK4RevBook5.complete183980,
   doubleK4RevBook5.complete65882,
   doubleK4RevBook5.complete61508,
   doubleK4RevBook5.complete22142,
   doubleK4RevBook5.complete9020,
   doubleK4RevBook5.complete60050,
   doubleK4RevBook5.complete2702,
   doubleK4RevBook5.complete65720,
   doubleK4RevBook5.complete26354,
   doubleK4RevBook5.complete13232,
   doubleK4RevBook5.complete6914,
   doubleK4RevBook5.complete2540,
   doubleK4RevBook5.complete1082,
   doubleK4RevBook5.complete6752,
   doubleK4RevBook5.complete65666,
   doubleK4RevBook5.complete2486,
   doubleK4RevBook5.complete6698,
   doubleK4RevBook5.complete20180,
   doubleK4RevBook5.complete20018,
   doubleK4RevBook5.complete578,
   doubleK4RevBook5.complete59330,
   doubleK4RevBook5.complete19964,
   doubleK4RevBook5.complete6842,
   doubleK4RevBook5.complete524,
   doubleK4RevBook5.complete362,
   doubleK4RevBook5.complete308,
   doubleK4RevBook5.complete59540,
   doubleK4RevBook6.complete59378,
   doubleK4RevBook6.complete20012,
   doubleK4RevBook6.complete6890,
   doubleK4RevBook6.complete572,
   doubleK4RevBook6.complete410,
   doubleK4RevBook6.complete59324,
   doubleK4RevBook6.complete518,
   doubleK4RevBook6.complete356,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[12]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4RevModeSpans3
