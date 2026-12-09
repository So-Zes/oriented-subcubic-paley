module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible26Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible26Rows19

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x76991da8978075e19d786b5e8427a215e99a7a991ea8c7ad31eb5c7ae31eb9cac0bab0eeac3dab446ad2a6b4c1ad326b4e9ad406bc62af38abda2af6aad073b41d2d481b5406dc54b7192dd13b7652e01db9112e48db9336e505bb192ecd2cc0bb30a9cca1b3302ccd9b3712d40cf511bd44cf515bd4a135344d80776302d8d136364d9b2b670a ++
      wordBlock 18 35 0x1d95376d6de85a7a656e50db9636ec2dbb656eda5bb6b732e6cd8db36d6cdbdb3716d42cf5234d4a0f52b4d4d8f5754d80b5b06e6c1d9b0ae6e609b9926e999ba896ed85bba1740cdd84376205d993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible26Modes.m985.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x19530658d196b469021a468699a8c89a32368c91a32668cb1a32e68ea263aa18ed863c2a8f2a63cd28f38a3cea949d2528494bd25a1b96a265ac9973465d949891262859a8726a8c9ab2a6acc9b0b66cad9b34b302ecc2a73246cc99b3286ccc0b3366cdc4b3749d40cf511bd456f5173d49135689d5c475771d8277611dd8d9366cad9c4b674a ++
      wordBlock 18 37 0x25a8c971925da49a86a6b9c9b0966da5cd8db3732d5cc75754d5dd36305d9a3032f60d32435a90e34839020e6083992149d0534414d9053a41530454c91550455491634459131654c595b1664c624418e9064cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible26Modes.m985.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x39b28e70a39c48e78a39e48ea1c3ae30eb9c3ae9136364d9d937494e1193c2a4f1893d624f68956d155bc5574955d4558135606d58435644d59435654d5c5457651674a5a07568425a409695a5b0b56c645b593302ecc2a73246cc99b3286ccd9b3689cdc4b511bd456f5173d49135274d4c0f5344d5b47609dd82b7611dd85736284d8c0b668d ++
      wordBlock 18 38 0x36e8d59935758d68455b6b73226ccd8b36d6cdbcb36f6cdc5b374ed42cf52b4d4d8f63052d0a4b4a92d404b5a92d8d8b7122ed84bba12ee88d4813540cd63135bc4d71135e50da1b36c6cdba439034e48539234e58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible26Modes.m985.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span985 : BetaIrreducible26Modes.m985.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))


end Seven.GateBits.BetaIrreducible26Rows19
