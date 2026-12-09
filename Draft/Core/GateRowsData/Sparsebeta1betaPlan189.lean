module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan189

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3084 : Array Nat := (wordBlock 8 60 0x81c381a981c381a981c381a981c381a900000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d3084 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.high 3), .directed (.low 1) (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0xb9b9b9b900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b3084_0 : List Nat := wordBlock 24 60 0x90c85b90c79790c23b8b6eb88afe2c8ab3248a99e08a98588a8da08760b286bfea844c2383db978269897f305b7f0ad77e9a4b7e4f437e423f7e3f2f79a1297950c577102874c7ec747ce470c552709fce6f9aa16f85316de1916053265dd53a5b173457225352b82952ad71528729494be348900a4692e9462ac946256d4086383fe19c3fcc2c2c928f26e0e023cd3f2328a32313331db00d1a76df1217d4120d1c11e6d40ed86c0d20fe0cb8de0cb38207efb5 ++
      wordBlock 24 36 0xc80107c7603fc60cf6c4e0fec47072c4256ac40c26c40a9ec3ffe6bfd0b0bfab2cbf3aa0beef98bee294bedf84be976fbe81ffbbdbcfb56841b51d39b31314b2c2b0ae81e6ae3723ae119fadec1bad81afad80ebad7b8faa373daa11b9a1051ca09490917dcf91584b9132c7
theorem h3084_0 : d3084.checked b3084_0=true := by decide +kernel

def bad3084 : List Nat := b3084_0
theorem ok3084 : d3084.checked bad3084=true :=
  h3084_0

end Seven.GateBits.Sparsebeta1betaPlan189
