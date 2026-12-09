module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook5
public import Draft.Core.GateRowsData.cubeBook6

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans3

open GateSheet

def rows : List ModeRow := [
  cubeModes.m236772,
  cubeModes.m118674,
  cubeModes.m197406,
  cubeModes.m79308,
  cubeModes.m39942,
  cubeModes.m184284,
  cubeModes.m66186,
  cubeModes.m26820,
  cubeModes.m13698,
  cubeModes.m22446,
  cubeModes.m60354,
  cubeModes.m197244,
  cubeModes.m22284,
  cubeModes.m178290,
  cubeModes.m60192,
  cubeModes.m20826,
  cubeModes.m7704,
  cubeModes.m20340,
  cubeModes.m205614,
  cubeModes.m30654,
  cubeModes.m243522,
  cubeModes.m9513,
  cubeModes.m186660,
  cubeModes.m68562,
  cubeModes.m29196,
  cubeModes.m16074,
  cubeModes.m11700,
  cubeModes.m67104,
  cubeModes.m10242,
  cubeModes.m79011,
  cubeModes.m256158,
  cubeModes.m138060,
  cubeModes.m98694,
  cubeModes.m183987,
  cubeModes.m361134,
  cubeModes.m243036,
  cubeModes.m203670,
  cubeModes.m85572,
  cubeModes.m190548,
  cubeModes.m199296,
  cubeModes.m81198,
  cubeModes.m41832,
  cubeModes.m186174,
  cubeModes.m68076,
  cubeModes.m28710,
  cubeModes.m15588,
  cubeModes.m237204,
  cubeModes.m119106]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook5.complete236772,
   cubeBook5.complete118674,
   cubeBook5.complete197406,
   cubeBook5.complete79308,
   cubeBook5.complete39942,
   cubeBook5.complete184284,
   cubeBook5.complete66186,
   cubeBook5.complete26820,
   cubeBook5.complete13698,
   cubeBook5.complete22446,
   cubeBook5.complete60354,
   cubeBook5.complete197244,
   cubeBook5.complete22284,
   cubeBook5.complete178290,
   cubeBook5.complete60192,
   cubeBook5.complete20826,
   cubeBook5.complete7704,
   cubeBook5.complete20340,
   cubeBook5.complete205614,
   cubeBook5.complete30654,
   cubeBook5.complete243522,
   cubeBook5.complete9513,
   cubeBook5.complete186660,
   cubeBook5.complete68562,
   cubeBook5.complete29196,
   cubeBook5.complete16074,
   cubeBook5.complete11700,
   cubeBook6.complete67104,
   cubeBook6.complete10242,
   cubeBook6.complete79011,
   cubeBook6.complete256158,
   cubeBook6.complete138060,
   cubeBook6.complete98694,
   cubeBook6.complete183987,
   cubeBook6.complete361134,
   cubeBook6.complete243036,
   cubeBook6.complete203670,
   cubeBook6.complete85572,
   cubeBook6.complete190548,
   cubeBook6.complete199296,
   cubeBook6.complete81198,
   cubeBook6.complete41832,
   cubeBook6.complete186174,
   cubeBook6.complete68076,
   cubeBook6.complete28710,
   cubeBook6.complete15588,
   cubeBook6.complete237204,
   cubeBook6.complete119106,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans3
