module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1Book1
public import Draft.Core.GateRowsData.prism1Book2
public import Draft.Core.GateRowsData.prism1Book3

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1ModeSpans1

open GateSheet

def rows : List ModeRow := [
  prism1Modes.m156,
  prism1Modes.m3408,
  prism1Modes.m3246,
  prism1Modes.m1788,
  prism1Modes.m9024,
  prism1Modes.m7566,
  prism1Modes.m3192,
  prism1Modes.m2706,
  prism1Modes.m7404,
  prism1Modes.m1572,
  prism1Modes.m1086,
  prism1Modes.m7350,
  prism1Modes.m6864,
  prism1Modes.m2472,
  prism1Modes.m1014,
  prism1Modes.m528,
  prism1Modes.m852,
  prism1Modes.m366,
  prism1Modes.m798,
  prism1Modes.m312,
  prism1Modes.m150,
  prism1Modes.m9244,
  prism1Modes.m4870,
  prism1Modes.m2521,
  prism1Modes.m9082,
  prism1Modes.m4708,
  prism1Modes.m7624,
  prism1Modes.m3250,
  prism1Modes.m2764,
  prism1Modes.m8920,
  prism1Modes.m7462,
  prism1Modes.m3088,
  prism1Modes.m2602,
  prism1Modes.m1144,
  prism1Modes.m13402,
  prism1Modes.m9028,
  prism1Modes.m4654,
  prism1Modes.m6679,
  prism1Modes.m13240,
  prism1Modes.m8866,
  prism1Modes.m7408,
  prism1Modes.m3034,
  prism1Modes.m6922,
  prism1Modes.m2548,
  prism1Modes.m6760,
  prism1Modes.m928,
  prism1Modes.m442,
  prism1Modes.m13186]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[5]!) = true := by decide +kernel

theorem spans : SpanList models[5]! rows :=
  ⟨prism1Book1.complete156,
   prism1Book1.complete3408,
   prism1Book1.complete3246,
   prism1Book1.complete1788,
   prism1Book1.complete9024,
   prism1Book1.complete7566,
   prism1Book1.complete3192,
   prism1Book1.complete2706,
   prism1Book1.complete7404,
   prism1Book1.complete1572,
   prism1Book2.complete1086,
   prism1Book2.complete7350,
   prism1Book2.complete6864,
   prism1Book2.complete2472,
   prism1Book2.complete1014,
   prism1Book2.complete528,
   prism1Book2.complete852,
   prism1Book2.complete366,
   prism1Book2.complete798,
   prism1Book2.complete312,
   prism1Book2.complete150,
   prism1Book2.complete9244,
   prism1Book2.complete4870,
   prism1Book2.complete2521,
   prism1Book2.complete9082,
   prism1Book2.complete4708,
   prism1Book2.complete7624,
   prism1Book2.complete3250,
   prism1Book2.complete2764,
   prism1Book2.complete8920,
   prism1Book2.complete7462,
   prism1Book2.complete3088,
   prism1Book2.complete2602,
   prism1Book2.complete1144,
   prism1Book2.complete13402,
   prism1Book2.complete9028,
   prism1Book2.complete4654,
   prism1Book2.complete6679,
   prism1Book2.complete13240,
   prism1Book2.complete8866,
   prism1Book3.complete7408,
   prism1Book3.complete3034,
   prism1Book3.complete6922,
   prism1Book3.complete2548,
   prism1Book3.complete6760,
   prism1Book3.complete928,
   prism1Book3.complete442,
   prism1Book3.complete13186,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[5]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1ModeSpans1
