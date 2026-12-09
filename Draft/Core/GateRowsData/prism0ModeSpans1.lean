module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism0Book1
public import Draft.Core.GateRowsData.prism0Book2
public import Draft.Core.GateRowsData.prism0Book3

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism0ModeSpans1

open GateSheet

def rows : List ModeRow := [
  prism0Modes.m156,
  prism0Modes.m3408,
  prism0Modes.m3246,
  prism0Modes.m1788,
  prism0Modes.m9024,
  prism0Modes.m7566,
  prism0Modes.m3192,
  prism0Modes.m2706,
  prism0Modes.m7404,
  prism0Modes.m1572,
  prism0Modes.m1086,
  prism0Modes.m7350,
  prism0Modes.m6864,
  prism0Modes.m2472,
  prism0Modes.m1014,
  prism0Modes.m528,
  prism0Modes.m852,
  prism0Modes.m366,
  prism0Modes.m798,
  prism0Modes.m312,
  prism0Modes.m150,
  prism0Modes.m9244,
  prism0Modes.m4870,
  prism0Modes.m2521,
  prism0Modes.m9082,
  prism0Modes.m4708,
  prism0Modes.m7624,
  prism0Modes.m3250,
  prism0Modes.m2764,
  prism0Modes.m8920,
  prism0Modes.m7462,
  prism0Modes.m3088,
  prism0Modes.m2602,
  prism0Modes.m1144,
  prism0Modes.m13402,
  prism0Modes.m9028,
  prism0Modes.m4654,
  prism0Modes.m6679,
  prism0Modes.m13240,
  prism0Modes.m8866,
  prism0Modes.m7408,
  prism0Modes.m3034,
  prism0Modes.m6922,
  prism0Modes.m2548,
  prism0Modes.m6760,
  prism0Modes.m928,
  prism0Modes.m442,
  prism0Modes.m13186]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[4]!) = true := by decide +kernel

theorem spans : SpanList models[4]! rows :=
  ⟨prism0Book1.complete156,
   prism0Book1.complete3408,
   prism0Book1.complete3246,
   prism0Book1.complete1788,
   prism0Book1.complete9024,
   prism0Book1.complete7566,
   prism0Book1.complete3192,
   prism0Book1.complete2706,
   prism0Book1.complete7404,
   prism0Book1.complete1572,
   prism0Book2.complete1086,
   prism0Book2.complete7350,
   prism0Book2.complete6864,
   prism0Book2.complete2472,
   prism0Book2.complete1014,
   prism0Book2.complete528,
   prism0Book2.complete852,
   prism0Book2.complete366,
   prism0Book2.complete798,
   prism0Book2.complete312,
   prism0Book2.complete150,
   prism0Book2.complete9244,
   prism0Book2.complete4870,
   prism0Book2.complete2521,
   prism0Book2.complete9082,
   prism0Book2.complete4708,
   prism0Book2.complete7624,
   prism0Book2.complete3250,
   prism0Book2.complete2764,
   prism0Book2.complete8920,
   prism0Book2.complete7462,
   prism0Book2.complete3088,
   prism0Book2.complete2602,
   prism0Book2.complete1144,
   prism0Book2.complete13402,
   prism0Book2.complete9028,
   prism0Book2.complete4654,
   prism0Book2.complete6679,
   prism0Book2.complete13240,
   prism0Book2.complete8866,
   prism0Book3.complete7408,
   prism0Book3.complete3034,
   prism0Book3.complete6922,
   prism0Book3.complete2548,
   prism0Book3.complete6760,
   prism0Book3.complete928,
   prism0Book3.complete442,
   prism0Book3.complete13186,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[4]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism0ModeSpans1
