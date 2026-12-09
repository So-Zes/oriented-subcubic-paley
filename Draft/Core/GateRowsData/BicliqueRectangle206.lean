module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs054FSound
public import Draft.Core.GateRowsData.Hubs213FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F206

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs054F.chart Hubs213F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a946cca05, 0xbf1ae2e, 0x1530f85c13, 0x18e3295c03,
   0x1962a86c24, 0xd08de17, 0xcd62036, 0x18cb292c2e,
   0x1a2b896e75, 0x1aa3e8ca17, 0x1aaaa46c06, 0x18e4654250]

def area0 : Nat := 0xef7df7f5a5d38e76fdac26b68ed47fde7dfbdfcda4b25cde65ff8ffebb2e7ffbeff7d3dfffb7e86cb3dc9e7e19ecb7a3bd6ff9dfff6779fe5ee5ff7f7ffadfbbfbbdfaf7aeafa7b2efbfdfbf7fd86f77fd4f7c4ffdfaef7befeeff2b2acb72b28ebb3fb4fffbffcfff36d8ade339d7ff3fbcada9ffebbf4f4d3dda7fe1b98e6a7ff867b6db06d0bf2369e99da7f83b83fde9affbfeeff7ffebfdbabebee3bcefff9da48869ffecff992c000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1711c0680c, 0x18138c2e0d, 0x19a470ea36, 0x19cc30780d,
   0x157174b027, 0xc4d8465, 0x16fac91005, 0x183b253471,
   0x1aa368fc06, 0x18e2c8e216, 0x1aa3e1ae2c, 0x1a5278c004]

def area1 : Nat := 0x90ce5369efa73f94de72b904e9fb96dc52896fe79e3cef5fd534e5b4535e7ff8e78002dffe0818616c7391a6427b08e413536c220534c428088863b5fff7ff97df6fb5ffe5b69aff7ffc39e0c200012ca00020a6c32db6d77fc1607fe53ec469830425835db57765df2582dff842400016f04b40020104000040025825bd0ef019427dabff9425969effe5966ff4b6ba7feb692900b680000b682ff0102042196977fd53965b41604618104

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x164aa8f23c, 0x1a3304e206, 0x1a5388d444, 0x1a62780c05,
   0x16b9c07805, 0x189b04ce17, 0x1a535c6e2e, 0x18c9a0702f,
   0x184220c006, 0x1a91c4a00d, 0x199b89522c, 0x1aabf1c03c]

def area2 : Nat := 0x7f41fd44c21fd04210714e501b666d95030e59f35c64119306f51f924093df664b110464839882401000f6f09206093947fa710824236bf9f677cdc00000000000000000000000039c15bd14510ac5670534549628e9ef673909027ff0828240529c000bef0efa1ef8ebb1844ffe3de07290da07fe3fbce63ffbcbaebcecf684fb9fefad8c5620002421908c72803180017fe4920184c41010409313da7ce70282c3323e800861328ab

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1889a0ae14, 0x168b04e251, 0x18dab8a027, 0x15fa98a024,
   0x18633c7805, 0x16f9a8c024, 0x1a54314c67, 0x1a13895c70]

def area3 : Nat := 0x40050a0505518c4001108400400040000000000000600900100000000000000000000000012402de925100000004431b790b680000b4819000100000001ed34fe9ad34b5c0040001bff6fa83ea63193ee60198026b2800016f05b413605f41104104010049002616db194600a1844cc7841429200201058024ebbf3fc8420080ce2d117ce70000082b4a812200005200000effa33ece312828caa25ec2700008e629a82b8fbef6550010611

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F206

namespace Seven.GateStar.Bank

theorem r001054213 : AllLabels ⟨0,0,1⟩ ⟨0,5,4⟩ ⟨2,1,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs054F.fits Hubs213F.fits Hubs001N.sound Hubs054F.sound Hubs213F.sound true 2 Joint.F206.selected Joint.F206.complete

end Seven.GateStar.Bank
