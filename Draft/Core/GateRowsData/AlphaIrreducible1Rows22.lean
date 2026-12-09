module

public import Draft.Core.GateRowsData.Suffix22111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible1Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible1Rows22

def input0 : Chunk := ⟨73,
      wordBlock 15 56 0xbb54c155c0838b27311443aac43035635ce985da63b59aa035466e8a5d1abb45807b01ae246c5098ab3188668acd539d89cd93a91a09d5016a26d520c2dd881b1b6305e7134e669d4cd05eaa1174b315a6334c68d8dd33876732cea39dc983aba8ca0eb51171906691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible1Modes.m371.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨74,
      wordBlock 15 58 0x1d18d431a83351c6a00e09374a3443a8cf5408a8b38d41cad3a197516ed65db1d01ea0c750a6a305d1abb45807b34567627006e121c49b9b27497548304ae206ce44c1ad85ab19e7134e669d2cd12ba26b82d70bae6b2ce659d473b938437106e642a82dd15c6c15122e91616b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible1Modes.m371.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨75,
      wordBlock 15 53 0x5c1ccd02e2ca887635076b341cea20d460aa035466e165d14bb59807b015e234c5098ab334566a9cec4c6cdc01b8487496ea45dda5123c40d8db1835b19e70a0e269cc1ba597532ee32895e2b4c6698dd33996751cee4c6add46511ec6c15122e916691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible1Modes.m371.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨76,
      wordBlock 15 57 0x3998ab10e569dacbb63a23b70b2ecaddacc06b845708ee15dc46989d31426304cd159d2b3b1309562d6e121d48bbb4a2475016a905c4cc6d99c8b3b4b8507134ea65d51bb8ca25744d6a845529b8ab71b3095e2a0c5699acb3996751cee4c1d5c41ba8ca0eb5415c485448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible1Modes.m371.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

theorem span371 : AlphaIrreducible1Modes.m371.Ranked models[1]! AlphaPrefixes.p32 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3)))


end Seven.GateBits.AlphaIrreducible1Rows22
