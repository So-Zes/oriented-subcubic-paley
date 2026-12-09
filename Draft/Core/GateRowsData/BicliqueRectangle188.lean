module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F188

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs051F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3568b3907202, 0x33a8eb209204, 0x319711d87a22, 0x31672248b201,
   0x31d733213a02, 0x3568b1c87608, 0x33a72aacc80c, 0x3568e465563d,
   0x3568eaa95273, 0x3568b3207611, 0x2f3591ac4615, 0x32c6b1ac6415]

def area0 : Nat := 0xda2ffbffebdfaefa2dd2dfeff599fa5dfaffedfe09f6fdf879e175b5fe9cf8ffa2d53dbaeef8bde3f10bb63e50f9e7678fd63779fe77dbd2ff6f79f5f53b8f424798f3a5ee97c67610bd76fcdbf76f7dd8a6c79b566f68bfe7fe8f7a1be8b501529f9465e97763ff979827d9f3a1e3855656e873e1ee835456e93be2f78fc42ed8f943e79d9e3f58dce3f18d240370bdc35384ee3d091e63ce97ba5f19d842e5999267589c6360091425599

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31e87ab0e432, 0x34880b75005c, 0x33a722ace401, 0x350759f4a83d,
   0x3486eb0d4687, 0x6751679190640f, 0x33a843758064, 0x354a9475ccab,
   0x348962b4e401, 0x3568d2b0aa32, 0x355a9390ec00, 0x35676274c802]

def area1 : Nat := 0x8200000d2854210081120060372b46ad3a856ae62ad4a55ab802a29a82282101a4f69b004160ac02938a08217039c2319ba02da9ba02c4835a5d699da76da9ac22d29d6ae102f4a698a822b086000408380004018022998a003db950e613074a4190b4af5b1feaff29f68dfbbbe8e60b0a4ab0b7ce4ebb5a4cf3940090020008000500c000024f88bee6ff0bf6adfbb7a45fb9beaeb8bf6efdabbcafd2bbeef083de2e8a1920ec83562c280

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3568c3914800, 0x35399b90c829, 0x31d64284aa3b, 0x18eb855c73,
   0x35184374c802, 0x3418b2747602, 0x316499f48e3a, 0x31d721c8a004,
   0x34875aa0fa3a, 0x3335621c6401, 0x3566b9c87202, 0x2d16021ca620]

def area2 : Nat := 0x1c2208206406088c2239a9e79080420000000007985044690d60008408406941e556111e525265612da6d692d871412d86000239a04000008e6238a8e69d86521a903328ad073e58d220a421820000000141231a8c2a48b0242128928e431924c5bbc2674d18060000da456599b6f5e902222180a607315964210f08d481fa8eea1b88e002a20acb312c71ab38a6f238808102220a688a82c080b00c80220084a1020682280064830000882

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1732a07205, 0x18e2b4e401, 0x1722b4ec02, 0x1a83947802,
   0x31d4e9c87204, 0x3568eb84e423, 0x3548c39956a8, 0x31d722b4e424]

def area3 : Nat := 0x9b620c0c107cc9a301040230040043080000000000020824200034c17105cc171040003000d08c92694812234c91968b9a12c8692108208a030220009003b800801a01280e980e60fba3ae04aa24004a018605083281041892344175279c15504ac00001208082000088240000000000d305c417305c411000c000003041a100480d30404022000000000000000000000000000003401cc275099c235090001401c02710940045001001001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F188

namespace Seven.GateStar.Bank

theorem r001051441 : AllLabels ⟨0,0,1⟩ ⟨0,5,1⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs051F.fits Hubs441F.fits Hubs001N.sound Hubs051F.sound Hubs441F.sound true 2 Joint.F188.selected Joint.F188.complete

end Seven.GateStar.Bank
