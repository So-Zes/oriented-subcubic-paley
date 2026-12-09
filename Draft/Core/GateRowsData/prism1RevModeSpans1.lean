module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1RevBook1
public import Draft.Core.GateRowsData.prism1RevBook2
public import Draft.Core.GateRowsData.prism1RevBook3

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1RevModeSpans1

open GateSheet

def rows : List ModeRow := [
  prism1RevModes.m156,
  prism1RevModes.m3408,
  prism1RevModes.m3246,
  prism1RevModes.m1788,
  prism1RevModes.m9024,
  prism1RevModes.m7566,
  prism1RevModes.m3192,
  prism1RevModes.m2706,
  prism1RevModes.m7404,
  prism1RevModes.m1572,
  prism1RevModes.m1086,
  prism1RevModes.m7350,
  prism1RevModes.m6864,
  prism1RevModes.m2472,
  prism1RevModes.m1014,
  prism1RevModes.m528,
  prism1RevModes.m852,
  prism1RevModes.m366,
  prism1RevModes.m798,
  prism1RevModes.m312,
  prism1RevModes.m150,
  prism1RevModes.m9244,
  prism1RevModes.m4870,
  prism1RevModes.m2521,
  prism1RevModes.m9082,
  prism1RevModes.m4708,
  prism1RevModes.m7624,
  prism1RevModes.m3250,
  prism1RevModes.m2764,
  prism1RevModes.m8920,
  prism1RevModes.m7462,
  prism1RevModes.m3088,
  prism1RevModes.m2602,
  prism1RevModes.m1144,
  prism1RevModes.m13402,
  prism1RevModes.m9028,
  prism1RevModes.m4654,
  prism1RevModes.m6679,
  prism1RevModes.m13240,
  prism1RevModes.m8866,
  prism1RevModes.m7408,
  prism1RevModes.m3034,
  prism1RevModes.m6922,
  prism1RevModes.m2548,
  prism1RevModes.m6760,
  prism1RevModes.m928,
  prism1RevModes.m442,
  prism1RevModes.m13186]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[11]!) = true := by decide +kernel

theorem spans : SpanList models[11]! rows :=
  ⟨prism1RevBook1.complete156,
   prism1RevBook1.complete3408,
   prism1RevBook1.complete3246,
   prism1RevBook1.complete1788,
   prism1RevBook1.complete9024,
   prism1RevBook1.complete7566,
   prism1RevBook1.complete3192,
   prism1RevBook1.complete2706,
   prism1RevBook1.complete7404,
   prism1RevBook1.complete1572,
   prism1RevBook2.complete1086,
   prism1RevBook2.complete7350,
   prism1RevBook2.complete6864,
   prism1RevBook2.complete2472,
   prism1RevBook2.complete1014,
   prism1RevBook2.complete528,
   prism1RevBook2.complete852,
   prism1RevBook2.complete366,
   prism1RevBook2.complete798,
   prism1RevBook2.complete312,
   prism1RevBook2.complete150,
   prism1RevBook2.complete9244,
   prism1RevBook2.complete4870,
   prism1RevBook2.complete2521,
   prism1RevBook2.complete9082,
   prism1RevBook2.complete4708,
   prism1RevBook2.complete7624,
   prism1RevBook2.complete3250,
   prism1RevBook2.complete2764,
   prism1RevBook2.complete8920,
   prism1RevBook2.complete7462,
   prism1RevBook2.complete3088,
   prism1RevBook2.complete2602,
   prism1RevBook2.complete1144,
   prism1RevBook2.complete13402,
   prism1RevBook2.complete9028,
   prism1RevBook2.complete4654,
   prism1RevBook2.complete6679,
   prism1RevBook2.complete13240,
   prism1RevBook2.complete8866,
   prism1RevBook3.complete7408,
   prism1RevBook3.complete3034,
   prism1RevBook3.complete6922,
   prism1RevBook3.complete2548,
   prism1RevBook3.complete6760,
   prism1RevBook3.complete928,
   prism1RevBook3.complete442,
   prism1RevBook3.complete13186,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[11]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1RevModeSpans1
