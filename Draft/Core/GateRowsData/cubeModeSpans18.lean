module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook29
public import Draft.Core.GateRowsData.cubeBook30
public import Draft.Core.GateRowsData.cubeBook31

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans18

open GateSheet

def rows : List ModeRow := [
  cubeModes.m180154,
  cubeModes.m62056,
  cubeModes.m22690,
  cubeModes.m9568,
  cubeModes.m60598,
  cubeModes.m354628,
  cubeModes.m236530,
  cubeModes.m197164,
  cubeModes.m79066,
  cubeModes.m184042,
  cubeModes.m22204,
  cubeModes.m60112,
  cubeModes.m178048,
  cubeModes.m413380,
  cubeModes.m374014,
  cubeModes.m255916,
  cubeModes.m360892,
  cubeModes.m356518,
  cubeModes.m238420,
  cubeModes.m199054,
  cubeModes.m80956,
  cubeModes.m41590,
  cubeModes.m185932,
  cubeModes.m28468,
  cubeModes.m24094,
  cubeModes.m355060,
  cubeModes.m236962,
  cubeModes.m118864,
  cubeModes.m197596,
  cubeModes.m79498,
  cubeModes.m184474,
  cubeModes.m66376,
  cubeModes.m180100,
  cubeModes.m62002,
  cubeModes.m22636,
  cubeModes.m9514,
  cubeModes.m60544,
  cubeModes.m354574,
  cubeModes.m236476,
  cubeModes.m197110,
  cubeModes.m79012,
  cubeModes.m183988,
  cubeModes.m22150,
  cubeModes.m60058,
  cubeModes.m354412,
  cubeModes.m196948,
  cubeModes.m177994,
  cubeModes.m354358]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook29.complete180154,
   cubeBook29.complete62056,
   cubeBook29.complete22690,
   cubeBook29.complete9568,
   cubeBook29.complete60598,
   cubeBook29.complete354628,
   cubeBook29.complete236530,
   cubeBook29.complete197164,
   cubeBook29.complete79066,
   cubeBook29.complete184042,
   cubeBook29.complete22204,
   cubeBook30.complete60112,
   cubeBook30.complete178048,
   cubeBook30.complete413380,
   cubeBook30.complete374014,
   cubeBook30.complete255916,
   cubeBook30.complete360892,
   cubeBook30.complete356518,
   cubeBook30.complete238420,
   cubeBook30.complete199054,
   cubeBook30.complete80956,
   cubeBook30.complete41590,
   cubeBook30.complete185932,
   cubeBook30.complete28468,
   cubeBook30.complete24094,
   cubeBook30.complete355060,
   cubeBook30.complete236962,
   cubeBook30.complete118864,
   cubeBook30.complete197596,
   cubeBook30.complete79498,
   cubeBook30.complete184474,
   cubeBook30.complete66376,
   cubeBook30.complete180100,
   cubeBook30.complete62002,
   cubeBook30.complete22636,
   cubeBook30.complete9514,
   cubeBook30.complete60544,
   cubeBook30.complete354574,
   cubeBook30.complete236476,
   cubeBook30.complete197110,
   cubeBook31.complete79012,
   cubeBook31.complete183988,
   cubeBook31.complete22150,
   cubeBook31.complete60058,
   cubeBook31.complete354412,
   cubeBook31.complete196948,
   cubeBook31.complete177994,
   cubeBook31.complete354358,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans18
