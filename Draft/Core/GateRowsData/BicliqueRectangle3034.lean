module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3034

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs434F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66e6118d51fcd3, 0x53edc622aa866d, 0x62e8a314654a4f, 0x46ccaa4979fcd3,
   0x578655eb7a866d, 0x4ca368522d4a4f, 0x5b85e45442684f, 0x5d8d72f442866d,
   0x473531b42a866d, 0x5246f6f5314a4f, 0x524ad655254a4f, 0x5bc9b6529a924f]

def area0 : Nat := 0x1502f78945bb2a710a208ddfbd7cddebf7addab778d493f1a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x4948b6e30a226d, 0x90204ab314654c4f, 0x8c4e2a832c654a4f, 0x95274356d98ea711,
   0x8c55a5f45549949a, 0x9de2c632fb1a3c9a, 0x4630ca33691660, 0x462a38bb74b888,
   0x466fd9ba1dba60, 0x4c6de45c3a684f, 0x4c2ab655254a4f, 0x58c5e6f2fa226d]

def area1 : Nat := 0x410400000020090000000d1b804a00900280020004012b049e91d05101104010040000985405408826136938c15c810004

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x68a6118d51fcd3, 0x8d5ff4e65464e84f, 0xa58c34e652194a4f, 0x6048a314654a4f,
   0x8d514ad32c654a4f, 0x4d48a9b8ce2ec1, 0x9cc92ff6b98a2ec1, 0x99ca26271b751660,
   0x9fa96316ab691660, 0x98886a92f386146d, 0x814c2a344d1c7c16, 0x9893c86652a26e4f]

def area2 : Nat := 0xa2012402000000002ecc04908e0230002002100440a083b808600000ce0000000806a24801aa0028bf201880200e6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8d97cd332c614a4f, 0x99617492f31a3c9a, 0x4ca5f8698e909a, 0x4c65287531949a,
   0x4dd192fd31949a, 0x57ee38ad54de16, 0x4034919a7daa27, 0x414d52ed1cde16,
   0x4050a334dca616, 0x4b8d460224a616, 0x989c4c2652aa846d, 0xa6cbed4868d6869a]

def area3 : Nat := 0x2c0009004488300140020000003208c091026408a0204001004800000000008028400c0204011006008402d000400c000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x8c4e31032c65424f, 0x80cea2c6ad18de16, 0x5894a332862e2c, 0x408c08d4e4a616,
   0x4630c62d093e27, 0x4c4c119bf26e16, 0x8c4a10b3729e924f, 0x52d4b6f2f62e6d,
   0x5a6ff655249ca6, 0x5f4be45c2a6e4f, 0x40ae619cdd3e27, 0x4063d3345e6e16]

def area4 : Nat := 0x98a6408116d50c10003581da44525d2652db8ef400100000006098000290011c0001840008001040280042008800

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x50d424f9cca616, 0x58b46509ba2e16, 0x576c119bf26e16, 0x8c4ea606a224a616,
   0x4cca37e14e6e27, 0x8c47cdf35175aa27, 0x408bf7e1811016, 0xa55a86387531949a,
   0x8e46d192fd31949a, 0x692de45c3a684f, 0x4744385996909a, 0x450c23345e6e16]

def area5 : Nat := 0x90a5802c82d44080006290003002d9a400298a440048034090000000000441000050011000140040041004204000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x4314c62a7e2e2c, 0x42b1019cdd3e27, 0x9893e51428ce6e16, 0x8d9890d3729e924f,
   0x4d6bf1b531a69a, 0x980c43e4dc6dae2c, 0x999c603509ba2e16, 0x85188ce8d554a616,
   0x8ccea057e14e6e27, 0x4dedca9531a69a, 0xa561b026f5254a4f, 0x8c578a62f42a866d]

def area6 : Nat := 0x20028494000212c81100028412586840a42ea1a84140010000800083000004018042020a0c28a0000a4a88082028008

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x4d4bf333f26e16, 0x5565b19ab9aa27, 0x4728533554a616, 0x69a6e730c66e16,
   0x47abd33398c016, 0x57e5339b113e27, 0x4c65e6f472684f, 0x4b2664fd087c16,
   0x5321a7e175aa27, 0x5f02d50a24a616, 0xb597d026aaaa866d, 0x6549f654654a4f]

def area7 : Nat := 0x1c7471b180420040060010001311198520184b4703184661f0000000000000012100881110400022040002204c40120400

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0x8f11745374654a4f, 0x999fe628ba7daa27, 0x8e54ec44fcdca616, 0x5cc3187975aa27,
   0x4e4fc61220a616, 0x50c6287975aa27, 0x4153688181aa27, 0x5febea73294a4f,
   0x4050fa8a81aa27, 0x801a8ff6aa24a616, 0x800d54737175aa27, 0x80c46d4609b8a616]

def area8 : Nat := 0x20e800720001550a301a400001050fd40d422a410620e800100000000280000000000000080a000400b200800000208084

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x5566f6f5254a4f, 0x5fabd45c3a6e4f, 0x9c57f016aaa2866d, 0x43e3357181aa27,
   0x4aaa7a11811016, 0xa49a745374614a4f, 0x8e4caad4d4666e4f, 0x945514e654614a4f,
   0xb3d38616f2194a4f, 0x52adca59be24a6, 0xa6a1b026f5254a4f, 0x5288b6e30a226d]

def area9 : Nat := 0x92100000000400000000010000001000000000000092108000604188000149aa6e1ad956610d06360d98c7618c8404

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x668658b549949a, 0x4674c50b7cc027, 0x4934a332862e2c, 0x47d0c62d093e27]

def area10 : Nat := 0x1404000000040000000001214410000450410000000010000000000000000000000004000000000000000010000005

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

end Seven.GateStar.Joint.F3034

namespace Seven.GateStar.Bank

theorem r133434142 : AllLabels ⟨1,3,3⟩ ⟨4,3,4⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs133N.fits Hubs434F.fits Hubs142F.fits Hubs133N.sound Hubs434F.sound Hubs142F.sound Joint.F3034.complete.read

end Seven.GateStar.Bank
