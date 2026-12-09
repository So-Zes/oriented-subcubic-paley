module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan

@[expose] public section

/-! # The three scalar orbits of the leading run in tetrahedron 527 -/

namespace Seven.GateBits.Fork527

def mode : ModeRow := ⟨527,1,[]⟩

def prefixes : Array Nat := #[0,1,3]

private def zero : Chunk := ⟨0, wordBlock 12 30
  0xf615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d1201b02d0362764ad6f16f691bb5cdad2646d2b63⟩

private def one : Chunk := ⟨1, wordBlock 12 30
  0xf615b1ad23642d67681bb1bcad3a47928d2a64d12d6401b02d0362602764884ad6f291091bb5cdacdadb63da4⟩

private def three : Chunk := ⟨3, wordBlock 12 31
  0x2744a991a0f62366763a45496897928d2a64ac9d12d640362764886f16f26f6910b61daa2644896ce6d2912b49d95⟩

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem zero_ok : mode.check models[0]! zero=true :=
  ModeRow.check_cached (by decide +kernel) (by decide +kernel)

private theorem one_ok : mode.check models[0]! one=true :=
  ModeRow.check_cached (by decide +kernel) (by decide +kernel)

private theorem three_ok : mode.check models[0]! three=true :=
  ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span : mode.Ranked models[0]! prefixes 0 3 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=prefixes) zero (by decide +kernel) zero_ok).append
    (ModeRow.Ranked.leaf (j:=1) (ids:=prefixes) one (by decide +kernel) one_ok)).append
    (ModeRow.Ranked.leaf (j:=2) (ids:=prefixes) three (by decide +kernel) three_ok)

end Seven.GateBits.Fork527
