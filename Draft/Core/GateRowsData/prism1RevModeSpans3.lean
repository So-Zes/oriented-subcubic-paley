module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism1RevBook4
public import Draft.Core.GateRowsData.prism1RevBook5
public import Draft.Core.GateRowsData.prism1RevBook6

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism1RevModeSpans3

open GateSheet

def rows : List ModeRow := [
  prism1RevModes.m6682,
  prism1RevModes.m850,
  prism1RevModes.m364,
  prism1RevModes.m202,
  prism1RevModes.m6628,
  prism1RevModes.m310,
  prism1RevModes.m148,
  prism1RevModes.m130,
  prism1RevModes.m1222,
  prism1RevModes.m1060,
  prism1RevModes.m574,
  prism1RevModes.m6838,
  prism1RevModes.m1006,
  prism1RevModes.m520,
  prism1RevModes.m358,
  prism1RevModes.m304,
  prism1RevModes.m286,
  prism1RevModes.m9236,
  prism1RevModes.m9074,
  prism1RevModes.m7616,
  prism1RevModes.m3242,
  prism1RevModes.m2756,
  prism1RevModes.m7454,
  prism1RevModes.m1136,
  prism1RevModes.m13394,
  prism1RevModes.m9020,
  prism1RevModes.m13232,
  prism1RevModes.m7400,
  prism1RevModes.m6914,
  prism1RevModes.m6896,
  prism1RevModes.m2522,
  prism1RevModes.m578,
  prism1RevModes.m6734,
  prism1RevModes.m416,
  prism1RevModes.m6680,
  prism1RevModes.m362,
  prism1RevModes.m200,
  prism1RevModes.m7052,
  prism1RevModes.m6890,
  prism1RevModes.m1058,
  prism1RevModes.m572,
  prism1RevModes.m410,
  prism1RevModes.m6836,
  prism1RevModes.m518,
  prism1RevModes.m356,
  prism1RevModes.m338]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[11]!) = true := by decide +kernel

theorem spans : SpanList models[11]! rows :=
  ⟨prism1RevBook4.complete6682,
   prism1RevBook4.complete850,
   prism1RevBook4.complete364,
   prism1RevBook4.complete202,
   prism1RevBook5.complete6628,
   prism1RevBook5.complete310,
   prism1RevBook5.complete148,
   prism1RevBook5.complete130,
   prism1RevBook5.complete1222,
   prism1RevBook5.complete1060,
   prism1RevBook5.complete574,
   prism1RevBook5.complete6838,
   prism1RevBook5.complete1006,
   prism1RevBook5.complete520,
   prism1RevBook5.complete358,
   prism1RevBook5.complete304,
   prism1RevBook5.complete286,
   prism1RevBook5.complete9236,
   prism1RevBook5.complete9074,
   prism1RevBook5.complete7616,
   prism1RevBook5.complete3242,
   prism1RevBook5.complete2756,
   prism1RevBook5.complete7454,
   prism1RevBook5.complete1136,
   prism1RevBook5.complete13394,
   prism1RevBook5.complete9020,
   prism1RevBook5.complete13232,
   prism1RevBook5.complete7400,
   prism1RevBook5.complete6914,
   prism1RevBook5.complete6896,
   prism1RevBook5.complete2522,
   prism1RevBook5.complete578,
   prism1RevBook5.complete6734,
   prism1RevBook6.complete416,
   prism1RevBook6.complete6680,
   prism1RevBook6.complete362,
   prism1RevBook6.complete200,
   prism1RevBook6.complete7052,
   prism1RevBook6.complete6890,
   prism1RevBook6.complete1058,
   prism1RevBook6.complete572,
   prism1RevBook6.complete410,
   prism1RevBook6.complete6836,
   prism1RevBook6.complete518,
   prism1RevBook6.complete356,
   prism1RevBook6.complete338,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[11]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism1RevModeSpans3
