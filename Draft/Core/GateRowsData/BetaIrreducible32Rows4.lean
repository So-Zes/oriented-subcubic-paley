module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible32Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible32Rows4

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0xbb472ed5ccc6b736aad4e535792d8537631c6ed85d0337610dd8837664de01d7a109e91a7aa32b02ead406bc62b40ced073b7652e445b9236e4cdb9417302ecc99b3366d49135274d4a1356d1d5c47601dd84776284d9b29eacbaf595e15d7ac72b1aeaf2ab50f3d59c5b1ae6e209e882ad106d0f3d4c13615d743cdd8d3b8576e54dcc6bb33a6 ++
      wordBlock 18 16 0x769d2dc44bb46b3761d8a0367026c699b8aa743d9d8d2769c5daf17ab26d471b856ee549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible32Modes.m1568.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0xd853766820c91834a90d6a43902149d054811640c59931a408695a8ca1a3b618f0aa3da2948d2524494a125cd49765262449a8726a8c9ad33302ecc2bb3266cca1b3306ccd9b5033d49135274d5b4756f1d5c47601dd847762840d0a052301a06357960d0a434410e208523414c1054411a06a3a61d43cc33a61634c654d8f2ab668a9745331ae ++
      wordBlock 18 19 0x3519318a1065051a10a3ba1d41ce523094c025af396c0e5b1398c026acb9ac6e6d02cce9336aacde8b37aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible32Modes.m1568.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x369d0db0436c50e4404d90536614e2013cad4f59558805a0616c855b2356d5dcc6b733a4cda0b36aacde8b37aad8537631c2d0a4b4812d404bb6135404d6f135e44e48539b28ea1c3ad7138424f0a93daa558c558435640d5d9459b29691acc0bb30aecc99b3286ccc1b3366d40cf6284d5e58e54d39a2958d3d43cf5304d8575668a5a20b31ae ++
      wordBlock 18 16 0x35400db135b5316d5cd8c03635c393375073d4bd0b4282d998b7ae35100d67635e58da44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible32Modes.m1568.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

theorem span1568 : BetaIrreducible32Modes.m1568.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))


end Seven.GateBits.BetaIrreducible32Rows4
