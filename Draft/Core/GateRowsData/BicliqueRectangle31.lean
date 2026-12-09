module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F31

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd55f8d7490d42c00, 0xd2e3b0271b08ca20, 0x5d8ca4d194ae1e, 0xd09ccdc591bcba17,
   0x6a5026ba790205, 0x5fac951a247c17, 0x5f4cf519c4a024, 0x638dc51a287c00,
   0xd321cca55a987c08, 0xd39f6e2339444804, 0x64ce2490d81e0b, 0xd4e8d1379308ca17]

def area0 : Nat := 0x500c551462512e129c4011fec18b44347d3000c13800010010ca079d86787b2000000a0de646b048429a067c1bc06f0000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5faa33d1645c24, 0x5ae9a328f05802, 0x668ab491406c27, 0x68d1d6a1a87c03,
   0xc358e98350f02e01, 0x68b026a9645c17, 0x68cda519d4682e, 0x69cfb4f200802e,
   0x638ca531e4a028, 0x5f8d73c1345824, 0x62ae2571887228, 0xcd9fae44ca245e02]

def area1 : Nat := 0x2140da12144a3b7bc0880ff0002021004807204080e7c4d784b41da100e00104244c901881c98020040008004200001df

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcba20e24c2285c02, 0xbedaebe33990802e, 0xd09aeae411d07816, 0x68b13549bc8806,
   0x658fd6ba00782e, 0x5fadd6aae8c017, 0x68cc4451842e10, 0x6ad11761bcca16,
   0x67b138135cce2e, 0x6a9086d2c91261, 0x66d1c4d194ba28, 0x68cfd719a0ba24]

def area2 : Nat := 0x430001000819207805a32be0020108c1200640ad7100009717d808200c042012c8000109000132dc4a210e4401108209e

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68d216fa1cdc24, 0x6a9026b9949210, 0x604d4609948803, 0x66d156d3311431,
   0x68b355b9bc6e17, 0x66b10491406c1f, 0xd426cfc6ba386c2e, 0xd09b8a72e8f4501b,
   0xc6d8ec3351546c10, 0xca60adc610f04804, 0xd31f6b3389842e01]

def area3 : Nat := 0x1460104200010894980001440400000041014d0000000010826e184400018de000019027c904004021612480090600c4b6

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F31

namespace Seven.GateStar.Bank

theorem r001014514 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs514F.fits Hubs001N.sound Hubs014F.sound Hubs514F.sound true 2 Joint.F31.selected Joint.F31.complete

end Seven.GateStar.Bank
