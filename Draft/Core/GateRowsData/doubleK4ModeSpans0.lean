module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.doubleK4Book0
public import Draft.Core.GateRowsData.doubleK4Book1

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.doubleK4ModeSpans0

open GateSheet

def rows : List ModeRow := [
  doubleK4Modes.m7794,
  doubleK4Modes.m7632,
  doubleK4Modes.m13410,
  doubleK4Modes.m9036,
  doubleK4Modes.m7578,
  doubleK4Modes.m13248,
  doubleK4Modes.m13620,
  doubleK4Modes.m9246,
  doubleK4Modes.m7788,
  doubleK4Modes.m13458,
  doubleK4Modes.m9084,
  doubleK4Modes.m7626,
  doubleK4Modes.m13296,
  doubleK4Modes.m13404,
  doubleK4Modes.m9030,
  doubleK4Modes.m7572,
  doubleK4Modes.m13242,
  doubleK4Modes.m13188,
  doubleK4Modes.m7068,
  doubleK4Modes.m6906,
  doubleK4Modes.m6852,
  doubleK4Modes.m9240,
  doubleK4Modes.m13452,
  doubleK4Modes.m9078,
  doubleK4Modes.m7620,
  doubleK4Modes.m9024,
  doubleK4Modes.m13236,
  doubleK4Modes.m7062,
  doubleK4Modes.m6900,
  doubleK4Modes.m6846,
  doubleK4Modes.m184204,
  doubleK4Modes.m26740,
  doubleK4Modes.m22366,
  doubleK4Modes.m60274,
  doubleK4Modes.m20908,
  doubleK4Modes.m7786,
  doubleK4Modes.m184042,
  doubleK4Modes.m26578,
  doubleK4Modes.m22204,
  doubleK4Modes.m60112,
  doubleK4Modes.m20746,
  doubleK4Modes.m7624,
  doubleK4Modes.m1306,
  doubleK4Modes.m26416,
  doubleK4Modes.m1144,
  doubleK4Modes.m6841,
  doubleK4Modes.m183988,
  doubleK4Modes.m65890]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[6]!) = true := by decide +kernel

theorem spans : SpanList models[6]! rows :=
  ⟨doubleK4Book0.complete7794,
   doubleK4Book0.complete7632,
   doubleK4Book0.complete13410,
   doubleK4Book0.complete9036,
   doubleK4Book0.complete7578,
   doubleK4Book0.complete13248,
   doubleK4Book0.complete13620,
   doubleK4Book0.complete9246,
   doubleK4Book0.complete7788,
   doubleK4Book0.complete13458,
   doubleK4Book0.complete9084,
   doubleK4Book0.complete7626,
   doubleK4Book0.complete13296,
   doubleK4Book0.complete13404,
   doubleK4Book0.complete9030,
   doubleK4Book0.complete7572,
   doubleK4Book0.complete13242,
   doubleK4Book0.complete13188,
   doubleK4Book0.complete7068,
   doubleK4Book0.complete6906,
   doubleK4Book0.complete6852,
   doubleK4Book0.complete9240,
   doubleK4Book0.complete13452,
   doubleK4Book0.complete9078,
   doubleK4Book0.complete7620,
   doubleK4Book0.complete9024,
   doubleK4Book0.complete13236,
   doubleK4Book0.complete7062,
   doubleK4Book1.complete6900,
   doubleK4Book1.complete6846,
   doubleK4Book1.complete184204,
   doubleK4Book1.complete26740,
   doubleK4Book1.complete22366,
   doubleK4Book1.complete60274,
   doubleK4Book1.complete20908,
   doubleK4Book1.complete7786,
   doubleK4Book1.complete184042,
   doubleK4Book1.complete26578,
   doubleK4Book1.complete22204,
   doubleK4Book1.complete60112,
   doubleK4Book1.complete20746,
   doubleK4Book1.complete7624,
   doubleK4Book1.complete1306,
   doubleK4Book1.complete26416,
   doubleK4Book1.complete1144,
   doubleK4Book1.complete6841,
   doubleK4Book1.complete183988,
   doubleK4Book1.complete65890,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[6]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.doubleK4ModeSpans0
