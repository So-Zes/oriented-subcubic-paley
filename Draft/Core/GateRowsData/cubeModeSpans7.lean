module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook11
public import Draft.Core.GateRowsData.cubeBook12
public import Draft.Core.GateRowsData.cubeBook13

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans7

open GateSheet

def rows : List ModeRow := [
  cubeModes.m125634,
  cubeModes.m73146,
  cubeModes.m68772,
  cubeModes.m16284,
  cubeModes.m72660,
  cubeModes.m15798,
  cubeModes.m205662,
  cubeModes.m30702,
  cubeModes.m243570,
  cubeModes.m9561,
  cubeModes.m186708,
  cubeModes.m68610,
  cubeModes.m29244,
  cubeModes.m16122,
  cubeModes.m11748,
  cubeModes.m67152,
  cubeModes.m10290,
  cubeModes.m79059,
  cubeModes.m256206,
  cubeModes.m138108,
  cubeModes.m98742,
  cubeModes.m184035,
  cubeModes.m361182,
  cubeModes.m243084,
  cubeModes.m203718,
  cubeModes.m85620,
  cubeModes.m190596,
  cubeModes.m199344,
  cubeModes.m81246,
  cubeModes.m41880,
  cubeModes.m186222,
  cubeModes.m68124,
  cubeModes.m28758,
  cubeModes.m15636,
  cubeModes.m237252,
  cubeModes.m119154,
  cubeModes.m79788,
  cubeModes.m184764,
  cubeModes.m66666,
  cubeModes.m27300,
  cubeModes.m14178,
  cubeModes.m9804,
  cubeModes.m79302,
  cubeModes.m184278,
  cubeModes.m66180,
  cubeModes.m26814,
  cubeModes.m13692,
  cubeModes.m374142]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook11.complete125634,
   cubeBook11.complete73146,
   cubeBook11.complete68772,
   cubeBook11.complete16284,
   cubeBook11.complete72660,
   cubeBook11.complete15798,
   cubeBook11.complete205662,
   cubeBook11.complete30702,
   cubeBook11.complete243570,
   cubeBook12.complete9561,
   cubeBook12.complete186708,
   cubeBook12.complete68610,
   cubeBook12.complete29244,
   cubeBook12.complete16122,
   cubeBook12.complete11748,
   cubeBook12.complete67152,
   cubeBook12.complete10290,
   cubeBook12.complete79059,
   cubeBook12.complete256206,
   cubeBook12.complete138108,
   cubeBook12.complete98742,
   cubeBook12.complete184035,
   cubeBook12.complete361182,
   cubeBook12.complete243084,
   cubeBook12.complete203718,
   cubeBook12.complete85620,
   cubeBook12.complete190596,
   cubeBook12.complete199344,
   cubeBook12.complete81246,
   cubeBook12.complete41880,
   cubeBook12.complete186222,
   cubeBook12.complete68124,
   cubeBook12.complete28758,
   cubeBook12.complete15636,
   cubeBook12.complete237252,
   cubeBook12.complete119154,
   cubeBook12.complete79788,
   cubeBook12.complete184764,
   cubeBook12.complete66666,
   cubeBook13.complete27300,
   cubeBook13.complete14178,
   cubeBook13.complete9804,
   cubeBook13.complete79302,
   cubeBook13.complete184278,
   cubeBook13.complete66180,
   cubeBook13.complete26814,
   cubeBook13.complete13692,
   cubeBook13.complete374142,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans7
