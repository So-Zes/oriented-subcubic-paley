module

public import Draft.Core.GatePackedExceptions

@[expose] public section

/-! # Positions of the real permuted exceptional boundary words -/

namespace Seven.GateSheet.WideTransfer3x770

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def locations : ExceptionBlocks := ⟨7,#[0x46a0d32309d3062ae9a9f3878e8d2cd972a7ee512d1c1420270d04880601099206d9b062dc60b0e056291ef21c082ad7c623123a0],18,0x2449952e64d284c9454aee13e7a28ba4⟩

def addresses : Array Nat := (wordBlock 7 60 0x46a0d32309d3062ae9a9f3878e8d2cd972a7ee512d1c1420270d04880601099206d9b062dc60b0e056291ef21c082ad7c623123a0 ++
      wordBlock 7 18 0x2449952e64d284c9454aee13e7a28ba4).toArray

theorem locations_actual : locations.words.toArray=addresses := rfl

end Seven.GateSheet.WideTransfer3x770
