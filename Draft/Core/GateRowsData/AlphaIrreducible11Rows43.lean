module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible11Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible11Rows43

def input0 : Chunk := ⟨76,
      wordBlock 15 60 0x6952e141c4d38ab7234e569d3a3aa376b2ed8decad035a22b4476895d135a4e951d6a54d508aa3354a6b88d910b8597156e32dd1abb2b80d705ae15dc2c788d314262acc5698c1319a6374c90b94172a4668acd659d2b3a8e883d699ad675b1b0756156e20dcc85075aa0b82af1b06711 ++
      wordBlock 15 57 0x3d4a6296c535e22510ba34b5c06b81570ad503ad458aeb163633ac6959c838b27286e521ccc3b9c788af289eb13da5a227465691a5244a6695022a145518ab0b5622ad055a8ae6574130a5e14dc2ab8cb31a86358cd039a8b541eaa3d607ac4581ab2746740d115a42b488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible11Modes.m1091.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1091 : AlphaIrreducible11Modes.m1091.Ranked models[1]! AlphaPrefixes.p32 33 34 :=
  (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0)


end Seven.GateBits.AlphaIrreducible11Rows43
