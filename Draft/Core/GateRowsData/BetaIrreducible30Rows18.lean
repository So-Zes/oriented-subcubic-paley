module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible30Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible30Rows18

def input0 : Chunk := ⟨346,
      wordBlock 18 40 0x2d6b75344d4dd3615bd8910bba539028e58239628eb8d56051594456551674bcc2a353712ee88eb1acc2a7611ad8c14b50139414ea1c4f0a958435a06b3366d8474b42a2d408d7933a8753c2e4f19956335611168445a5735281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible30Modes.m826.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 48 0x55dc566ca5a1033266d48d35274d4ad35751d8913628039328e54a39608e58a3aa34eb9d5605158d456511599459d2f30a8ccd0752f1d4d075371d59cf57532d0b8bba25a117615ad85736285d9a33668d2d6a4bba15610d674a5a568b5aa358cd3c2e4f19958445a0733361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible30Modes.m826.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 46 0x35bc4ea8c3ae3156f15a103302ed8910bba539028e58239628eb8d4f09959945a17330a8d48c752f12d0b8d7943ac6956745a07730a9ccc0b5303d8c0b668cd9a34b429394153c2a5a06b30aecca1b5284d847762842d408b5aa358ccd7133a8755633561135281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible30Modes.m826.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 45 0xba21358d93840559db3300d41cf5344d5c5b615bd891366ca2d4a8e4ca3aa34eacd56051594456551674bd48c752f1d5d4f61182d0b93c29558d1681dcc2a7611ad8573668d2d0a4d6313a87158435a10b30aeccc18b502358cce5023a8753c66559cf5281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible30Modes.m826.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span826 : BetaIrreducible30Modes.m826.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))


end Seven.GateBits.BetaIrreducible30Rows18
