module

public import Draft.Core.GatePackedExceptions

@[expose] public section

/-! # Positions of the real permuted exceptional boundary words -/

namespace Seven.GateSheet.WideTransfer3x116

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def locations : ExceptionBlocks := ⟨7,#[0x298d9c3c810bf809d4aa56d5e28844c4ba3e35194042858c1c3cb177af8c196f0cac606b57b064cc205891430882883c758008a4],12,0x3475c3b68949395cc4836⟩

def addresses : Array Nat := (wordBlock 7 60 0x298d9c3c810bf809d4aa56d5e28844c4ba3e35194042858c1c3cb177af8c196f0cac606b57b064cc205891430882883c758008a4 ++
      wordBlock 7 12 0x3475c3b68949395cc4836).toArray

theorem locations_actual : locations.words.toArray=addresses := rfl

end Seven.GateSheet.WideTransfer3x116
