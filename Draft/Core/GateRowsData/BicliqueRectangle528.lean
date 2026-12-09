module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs351FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F528

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs351F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3488b2747a02, 0x33a80a74e604, 0x31652274e43c, 0x18b290c855,
   0x34f5621c6402, 0x3568b3207604, 0x35672a8cec32, 0x33a8b3994801,
   0x2a4471ac7a2a, 0x2d75fab10e5c, 0x354559385415, 0x31d6b2a84615]

def area0 : Nat := 0x305e79be63dad7a82d755fd5efbf8c7f94dff7fe5bff77fff844f8505941fd7b14d251294ad9f9e7f907fa7ee13dc15f179697393e49ddf5b08d7553fd2db5fb7f90dffcec635965bce0002082c525fd3f94d7412b68c379e4f90769d6ca37df6f37b86e31fc427b8ff96ff5ded7c0030321840ffbeeab6da4b2ab67e79fe41fe9fb84f7057c5c421ce4d82360d6c235c54bb8b65669de4b6f799d25f7927300808209941fb0fe437d24b48

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2fd6b1cc7623, 0x34a8b3000602, 0x348648f87415, 0x33a8ca740c04,
   0x2dd55a58c839, 0x3538d394c204, 0x33a8b405c439, 0x31a6a9705017,
   0x2e370a90d023, 0x2ac4394c5c18, 0x2e6541cc4002, 0x690731e080340c]

def area1 : Nat := 0x9efba3aeca45b6b9837ba86bafbac86992a64828027088182800490084804a4b084421b0875b586635bd16d2e3110c7cb188630080000092100229a8022d2202527b61492802748252216d3399eca4000a0a77bd06b0520d80f9293382c21ddac3ea14c0410ed954452081e63048210116421000842c21ff46e61fc4f599c425651fcc77d3fbc6b221a41963bfcaba2ff4f6d32648fd004036d3ff8dfd09648490ce6f9090002809fe6cb8e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2d5569d8b82e, 0x31579394d62a, 0x3504d9d87a04, 0x34843970802e,
   0x34f8f2acb804, 0x3478c3853a6f, 0x1a42b10e32, 0x3488d3746424,
   0x33a8b2a80a01, 0x1ab1acaa15, 0x33a7fb84e62f, 0x33a8c2ace04e]

def area2 : Nat := 0x96d3a94e43609000000005c34400c825d847e74201fd36b0996e3298a423fac3083f182ee0400b126c41b34d1083f66e59824a7dcdb2a092182000000005b440471090a524311ed3109b6d3f94f30fdf7b885655b855089c4279098c200000a217090002a8c6c13f856003d0d02001000a03925fa94a206814fa494a4080000010090a552900021a90e2210caca2ca92ca0bac0003b8de4a6b28a8a6badfca4000000192cee34a2868b0b28

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x355730e82a00, 0x3488c1ac6402, 0x3509d3c87a15, 0x34880b505a08,
   0x2dd52258ec32, 0x34875b58e623, 0x34896394c85c, 0x31e72274c806,
   0x31b3a0f45400, 0x3548c1d87604, 0x3516e2b4ec02, 0x33a86a8c722e]

def area3 : Nat := 0x866220a00002080000218082240a8a69d0e621800260102109cbba0ca41be86ff9b00e7b1afaecb7b92e6f3afba9df8bbe1021298002120a1063a9aca6a7a648081264008c22b0889269e9908604980001081ca60698020ca0ff27609ee235494a2012e7c29fef5f35bae7f3d0aa00000200100b086c214400e30106408ac02fd2bb0edf192aa841900010014004e397c640000602011fed5f35a84552524200000001821fec68214c86fb0

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x3548b2740602, 0x67501762fc3011, 0x1a4405ac15, 0x1ab2906423,
   0x3538eb758002, 0x3488c26ce43a, 0x34f643087637, 0x350733307604,
   0x2e1571cc4600, 0x32c8a3217c30, 0x33a8c2a86410, 0x32c359382a07]

def area4 : Nat := 0x9efb29ae8216bea8a2b182eb87a24e194204490092dd867f396d20040410b28b08119c28825b08a419246d32f6dc410a9834823bce0a5525aae17655d1610484627bc6ca20084cb25b4d26329e802b39888aa6386a380000000000000000000000001084200000000000817e59d869038d0ad830002e03fd0db420000203f00dc411907fa70802d215907d03b004c635f95fc346902400400c0120096412f08000000000000000005845001

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x69ec8569402e04]

def area5 : Nat := 0x100480212040000000000000000000000000000000000000000000000000000000000000000000000000000280208008022000c030a083002408200000100028008820000000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,5,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,5,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F528

namespace Seven.GateStar.Bank

theorem r001351141 : AllLabels ⟨0,0,1⟩ ⟨3,5,1⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs351F.fits Hubs141F.fits Hubs001N.sound Hubs351F.sound Hubs141F.sound true 1 Joint.F528.selected Joint.F528.complete

end Seven.GateStar.Bank
