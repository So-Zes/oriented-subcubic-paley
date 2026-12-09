module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4RevBook0
public import Draft.Core.GateRowsData.doubleK4RevBook1

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4RevModeSpans0

open GateSheet

def rows : List ModeRow := [
  doubleK4RevModes.m7794,
  doubleK4RevModes.m7632,
  doubleK4RevModes.m13410,
  doubleK4RevModes.m9036,
  doubleK4RevModes.m7578,
  doubleK4RevModes.m13248,
  doubleK4RevModes.m13620,
  doubleK4RevModes.m9246,
  doubleK4RevModes.m7788,
  doubleK4RevModes.m13458,
  doubleK4RevModes.m9084,
  doubleK4RevModes.m7626,
  doubleK4RevModes.m13296,
  doubleK4RevModes.m13404,
  doubleK4RevModes.m9030,
  doubleK4RevModes.m7572,
  doubleK4RevModes.m13242,
  doubleK4RevModes.m13188,
  doubleK4RevModes.m7068,
  doubleK4RevModes.m6906,
  doubleK4RevModes.m6852,
  doubleK4RevModes.m9240,
  doubleK4RevModes.m13452,
  doubleK4RevModes.m9078,
  doubleK4RevModes.m7620,
  doubleK4RevModes.m9024,
  doubleK4RevModes.m13236,
  doubleK4RevModes.m7062,
  doubleK4RevModes.m6900,
  doubleK4RevModes.m6846,
  doubleK4RevModes.m184204,
  doubleK4RevModes.m26740,
  doubleK4RevModes.m22366,
  doubleK4RevModes.m60274,
  doubleK4RevModes.m20908,
  doubleK4RevModes.m7786,
  doubleK4RevModes.m184042,
  doubleK4RevModes.m26578,
  doubleK4RevModes.m22204,
  doubleK4RevModes.m60112,
  doubleK4RevModes.m20746,
  doubleK4RevModes.m7624,
  doubleK4RevModes.m1306,
  doubleK4RevModes.m26416,
  doubleK4RevModes.m1144,
  doubleK4RevModes.m6841,
  doubleK4RevModes.m183988,
  doubleK4RevModes.m65890]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[12]!) = true := by decide +kernel

theorem spans : SpanList models[12]! rows :=
  ⟨doubleK4RevBook0.complete7794,
   doubleK4RevBook0.complete7632,
   doubleK4RevBook0.complete13410,
   doubleK4RevBook0.complete9036,
   doubleK4RevBook0.complete7578,
   doubleK4RevBook0.complete13248,
   doubleK4RevBook0.complete13620,
   doubleK4RevBook0.complete9246,
   doubleK4RevBook0.complete7788,
   doubleK4RevBook0.complete13458,
   doubleK4RevBook0.complete9084,
   doubleK4RevBook0.complete7626,
   doubleK4RevBook0.complete13296,
   doubleK4RevBook0.complete13404,
   doubleK4RevBook0.complete9030,
   doubleK4RevBook0.complete7572,
   doubleK4RevBook0.complete13242,
   doubleK4RevBook0.complete13188,
   doubleK4RevBook0.complete7068,
   doubleK4RevBook0.complete6906,
   doubleK4RevBook0.complete6852,
   doubleK4RevBook0.complete9240,
   doubleK4RevBook0.complete13452,
   doubleK4RevBook0.complete9078,
   doubleK4RevBook0.complete7620,
   doubleK4RevBook0.complete9024,
   doubleK4RevBook0.complete13236,
   doubleK4RevBook0.complete7062,
   doubleK4RevBook1.complete6900,
   doubleK4RevBook1.complete6846,
   doubleK4RevBook1.complete184204,
   doubleK4RevBook1.complete26740,
   doubleK4RevBook1.complete22366,
   doubleK4RevBook1.complete60274,
   doubleK4RevBook1.complete20908,
   doubleK4RevBook1.complete7786,
   doubleK4RevBook1.complete184042,
   doubleK4RevBook1.complete26578,
   doubleK4RevBook1.complete22204,
   doubleK4RevBook1.complete60112,
   doubleK4RevBook1.complete20746,
   doubleK4RevBook1.complete7624,
   doubleK4RevBook1.complete1306,
   doubleK4RevBook1.complete26416,
   doubleK4RevBook1.complete1144,
   doubleK4RevBook1.complete6841,
   doubleK4RevBook1.complete183988,
   doubleK4RevBook1.complete65890,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[12]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4RevModeSpans0
