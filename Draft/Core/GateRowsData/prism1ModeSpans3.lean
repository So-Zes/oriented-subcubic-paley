module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1Book4
public import Draft.Core.GateRowsData.prism1Book5
public import Draft.Core.GateRowsData.prism1Book6

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1ModeSpans3

open GateSheet

def rows : List ModeRow := [
  prism1Modes.m6682,
  prism1Modes.m850,
  prism1Modes.m364,
  prism1Modes.m202,
  prism1Modes.m6628,
  prism1Modes.m310,
  prism1Modes.m148,
  prism1Modes.m130,
  prism1Modes.m1222,
  prism1Modes.m1060,
  prism1Modes.m574,
  prism1Modes.m6838,
  prism1Modes.m1006,
  prism1Modes.m520,
  prism1Modes.m358,
  prism1Modes.m304,
  prism1Modes.m286,
  prism1Modes.m9236,
  prism1Modes.m9074,
  prism1Modes.m7616,
  prism1Modes.m3242,
  prism1Modes.m2756,
  prism1Modes.m7454,
  prism1Modes.m1136,
  prism1Modes.m13394,
  prism1Modes.m9020,
  prism1Modes.m13232,
  prism1Modes.m7400,
  prism1Modes.m6914,
  prism1Modes.m6896,
  prism1Modes.m2522,
  prism1Modes.m578,
  prism1Modes.m6734,
  prism1Modes.m416,
  prism1Modes.m6680,
  prism1Modes.m362,
  prism1Modes.m200,
  prism1Modes.m7052,
  prism1Modes.m6890,
  prism1Modes.m1058,
  prism1Modes.m572,
  prism1Modes.m410,
  prism1Modes.m6836,
  prism1Modes.m518,
  prism1Modes.m356,
  prism1Modes.m338]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[5]!) = true := by decide +kernel

theorem spans : SpanList models[5]! rows :=
  ⟨prism1Book4.complete6682,
   prism1Book4.complete850,
   prism1Book4.complete364,
   prism1Book4.complete202,
   prism1Book5.complete6628,
   prism1Book5.complete310,
   prism1Book5.complete148,
   prism1Book5.complete130,
   prism1Book5.complete1222,
   prism1Book5.complete1060,
   prism1Book5.complete574,
   prism1Book5.complete6838,
   prism1Book5.complete1006,
   prism1Book5.complete520,
   prism1Book5.complete358,
   prism1Book5.complete304,
   prism1Book5.complete286,
   prism1Book5.complete9236,
   prism1Book5.complete9074,
   prism1Book5.complete7616,
   prism1Book5.complete3242,
   prism1Book5.complete2756,
   prism1Book5.complete7454,
   prism1Book5.complete1136,
   prism1Book5.complete13394,
   prism1Book5.complete9020,
   prism1Book5.complete13232,
   prism1Book5.complete7400,
   prism1Book5.complete6914,
   prism1Book5.complete6896,
   prism1Book5.complete2522,
   prism1Book5.complete578,
   prism1Book5.complete6734,
   prism1Book6.complete416,
   prism1Book6.complete6680,
   prism1Book6.complete362,
   prism1Book6.complete200,
   prism1Book6.complete7052,
   prism1Book6.complete6890,
   prism1Book6.complete1058,
   prism1Book6.complete572,
   prism1Book6.complete410,
   prism1Book6.complete6836,
   prism1Book6.complete518,
   prism1Book6.complete356,
   prism1Book6.complete338,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[5]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1ModeSpans3
