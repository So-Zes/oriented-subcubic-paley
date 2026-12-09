module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.prism0Book4
public import Draft.Core.GateRowsData.prism0Book5
public import Draft.Core.GateRowsData.prism0Book6

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.prism0ModeSpans3

open GateSheet

def rows : List ModeRow := [
  prism0Modes.m6682,
  prism0Modes.m850,
  prism0Modes.m364,
  prism0Modes.m202,
  prism0Modes.m6628,
  prism0Modes.m310,
  prism0Modes.m148,
  prism0Modes.m130,
  prism0Modes.m1222,
  prism0Modes.m1060,
  prism0Modes.m574,
  prism0Modes.m6838,
  prism0Modes.m1006,
  prism0Modes.m520,
  prism0Modes.m358,
  prism0Modes.m304,
  prism0Modes.m286,
  prism0Modes.m9236,
  prism0Modes.m9074,
  prism0Modes.m7616,
  prism0Modes.m3242,
  prism0Modes.m2756,
  prism0Modes.m7454,
  prism0Modes.m1136,
  prism0Modes.m13394,
  prism0Modes.m9020,
  prism0Modes.m13232,
  prism0Modes.m7400,
  prism0Modes.m6914,
  prism0Modes.m6896,
  prism0Modes.m2522,
  prism0Modes.m578,
  prism0Modes.m6734,
  prism0Modes.m416,
  prism0Modes.m6680,
  prism0Modes.m362,
  prism0Modes.m200,
  prism0Modes.m7052,
  prism0Modes.m6890,
  prism0Modes.m1058,
  prism0Modes.m572,
  prism0Modes.m410,
  prism0Modes.m6836,
  prism0Modes.m518,
  prism0Modes.m356,
  prism0Modes.m338]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[4]!) = true := by decide +kernel

theorem spans : SpanList models[4]! rows :=
  ⟨prism0Book4.complete6682,
   prism0Book4.complete850,
   prism0Book4.complete364,
   prism0Book4.complete202,
   prism0Book5.complete6628,
   prism0Book5.complete310,
   prism0Book5.complete148,
   prism0Book5.complete130,
   prism0Book5.complete1222,
   prism0Book5.complete1060,
   prism0Book5.complete574,
   prism0Book5.complete6838,
   prism0Book5.complete1006,
   prism0Book5.complete520,
   prism0Book5.complete358,
   prism0Book5.complete304,
   prism0Book5.complete286,
   prism0Book5.complete9236,
   prism0Book5.complete9074,
   prism0Book5.complete7616,
   prism0Book5.complete3242,
   prism0Book5.complete2756,
   prism0Book5.complete7454,
   prism0Book5.complete1136,
   prism0Book5.complete13394,
   prism0Book5.complete9020,
   prism0Book5.complete13232,
   prism0Book5.complete7400,
   prism0Book5.complete6914,
   prism0Book5.complete6896,
   prism0Book5.complete2522,
   prism0Book5.complete578,
   prism0Book5.complete6734,
   prism0Book6.complete416,
   prism0Book6.complete6680,
   prism0Book6.complete362,
   prism0Book6.complete200,
   prism0Book6.complete7052,
   prism0Book6.complete6890,
   prism0Book6.complete1058,
   prism0Book6.complete572,
   prism0Book6.complete410,
   prism0Book6.complete6836,
   prism0Book6.complete518,
   prism0Book6.complete356,
   prism0Book6.complete338,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[4]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.prism0ModeSpans3
