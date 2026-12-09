module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan225

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3268 : Array Nat := (wordBlock 8 60 0x81e381c300e300000000000000000000000000000000000081e3000081e300008109810981e300008181000081000000a100000000000000 ++
      wordBlock 8 60 0xc3c32d2d00c30009c3c32d2d81818181c3c32d2d81818181a100a12da100a12d00000000a100a12dc3c32d2da1c3a10bc3c32d2da1c3a12d00c30000 ++
      wordBlock 8 60 0x810981c3810981c381098109810981090000000000000000000000000000000000c3000900c30009 ++
      wordBlock 8 60 0x8109810981c38109810981098109810900000000818181810000a10000000000000000000000000000000000 ++
      wordBlock 8 16 0xa10000000900c30009).toArray
def d3268 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed .zero (.low 4), .directed (.low 1) (.low 7), .directed (.low 4) .zero, .directed (.low 1) (.low 6), .directed (.low 6) (.low 1), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x4d50c00000000000004c04c05144c0480400200000 ++
      wordBlock 3 60 0xb76144b76492b7649220e20e00020eb7634fb7634e140 ++
      wordBlock 3 60 0x515515514514000000000000144144 ++
      wordBlock 3 60 0x514554514514000492008000000000000 ++
      wordBlock 3 16 0x1004144).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan225
