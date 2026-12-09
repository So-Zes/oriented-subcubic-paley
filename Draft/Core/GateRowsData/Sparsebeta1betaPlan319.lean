module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan319

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes5352 : Array Nat := (wordBlock 8 60 0x81008181a3810981a3810900000000000000008181000081810000008100810081008181a3810981a3810900000000000000008181000081810000 ++
      wordBlock 8 4 0x810081).toArray
def d5352 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.low 3) .zero, .directed (.low 1) (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x117676000050501111767600005050 ++
      wordBlock 2 4 0x11).toArray.map (fun i => commands[i]!)⟩

def b5352_0 : List Nat := wordBlock 23 60 0x45da408bb44917130a2e24c43b78a876ec107c0320f7f841aa608354a506a9120d5143f9d1a7f39e0f63f89ec7dc3b82aa770500e5d5c9cbaa4290cda52197c9bfe8937fc324f26a49e49c8bc019177fc22e53245ca2c8436b9086d020d81641b010835fe906bef1ecac23d954c72f628e5eb71aaf6c355ebc629f20c53cf18a23431444c5a53f0b4a771487c4290f6c49ea3093d3f10addc215b6441b630836b1106d5420da8c39807073007 ++
      wordBlock 23 40 0xb4d56b69aa9ed23efda47d8b48fa3691f0eca09e594127b0754160ea2eb9a025733efac5ad158b54e6fbf44df7e199e82d33d006678a64cf14597d5612faaa65720a4ae40d93baf12775c647b9048f70b91adf1235b8e46b6e48d6d58fa0811f40e5b2fc3365ef068a42ad146c59a5e0334b8e
theorem h5352_0 : d5352.checked b5352_0=true := by decide +kernel

def b5352_1 : List Nat := wordBlock 24 60 0xa5c7caa351af9e54919e5483976c2a976c239726ac97269797033e9703309664b996649d903d1f903cfc8ff7d28ff7bd8dc7768dc76f890fcd890fc688a68688a671819bde819bd07d80f47d80e67a6d2e7a6d277a4a8b7a4a7d731bdb731bd46c56876c566b6382f56382e7627c59627c4b6175bd6175af60748b607484606f21606f135f835f5f83585f68935f688c5f68855f68775e61e95e61db5d5b4d5d5b3f5c5fcf5c5fc15c55105c54fb5b4e745b4e5f ++
      wordBlock 24 17 0xc73a25c73a1ec21935c21920be2126be2118bb0d60bb0d59ba4b18b3bc0db3bc06b31ebcb31ea0acf722acf6ffa89566a5c7e6
theorem h5352_1 : d5352.checked b5352_1=true := by decide +kernel

def bad5352 : List Nat := (b5352_0 ++ b5352_1)
theorem ok5352 : d5352.checked bad5352=true :=
  (PointBits.Chart.checked_append _ h5352_0 h5352_1)

end Seven.GateBits.Sparsebeta1betaPlan319
