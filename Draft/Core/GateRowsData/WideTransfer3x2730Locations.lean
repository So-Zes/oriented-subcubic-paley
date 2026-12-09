module

public import Draft.Core.GatePackedExceptions

@[expose] public section

/-! # Positions of the real permuted exceptional boundary words -/

namespace Seven.GateSheet.WideTransfer3x2730

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def locations : ExceptionBlocks := ⟨7,#[0x92cd9346cf1eb96ae18b774ed82f54a15ad52b17234c852a43c6cea0389cfa22c64d172450c132a3068b1c4048f22282860610388],15,0x8080951a14380fe0c88afa247⟩

def addresses : Array Nat := (wordBlock 7 60 0x92cd9346cf1eb96ae18b774ed82f54a15ad52b17234c852a43c6cea0389cfa22c64d172450c132a3068b1c4048f22282860610388 ++
      wordBlock 7 15 0x8080951a14380fe0c88afa247).toArray

theorem locations_actual : locations.words.toArray=addresses := rfl

end Seven.GateSheet.WideTransfer3x2730
