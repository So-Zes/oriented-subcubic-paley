module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible2Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible2Rows1

def input0 : Chunk := ⟨52,
      wordBlock 15 55 0x53a4ac094a929906e85414a8355084a1c94c8c24694c12d325accda22a4055a4d6c9ade3768a5a5602ad6a8769281a5244a4e99b45420d071b0e3718a04540aa85050b4a54657014292b526c7940ca95a58c4b58a14342f4943d2a3a5674cd53641081a56f4c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible2Modes.m373.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 15 44 0x4c94b4821da1732341c6c38dc61b9a4ea29dd160aac505aa30ad616342e0953d2b8a67115ac2f226864d0f1b1a363c99c93a62c605ac508d61434a19951d2b32614cca9280a5ed0d912d695ad9081656d4c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible2Modes.m373.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 15 51 0x133756342c6a844b0dd0a8f281d5084b4416d12dac85ab3588a9015b42f6298193b4a8da5890b48214ac3b499b535b0a0715082a1c56313072751582ab14215ac2c585c13388a1495062c6a5e454ad2c605ac508d61429405280c99396b64c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible2Modes.m373.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 15 54 0x140b4aa62952a34148d426286c50e8a5a616952e446b78d931bb44ed29ec9424284e87692b70b0717082e1c5cc8d071b0e371898453a8a85050bd0b1a17042e2953c50a4a8315a92e205e4531aa81e508ca56a14342f2951d2b3256714054c90a01a1034ade⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible2Modes.m373.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 15 53 0x14c62f0a6e713b8a9855a870d0e5634cea29525c18d67291a588ab65613a4a839ac65a44d6f1b26376899353b4a7b55a452932649ccda9ad654a4ac2970e361ca15542d294385690b1a551cca32a0c5e55422ad6385072b38bda9b234c9cb5ae56f4c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible2Modes.m373.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 15 54 0xda596d02de46d8d483291a523cb6556d0424584c52a0e5b1cca89ac056d4bd81ade364c6ed146d2d68852b0b6a1daca4c2a105614ac6170e2e646c39428285e52a0b14163642c685c056b0bc826724e90a1196b0428385e52a325674cac4c912b7a6484c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible2Modes.m373.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 15 48 0x2f0a5e80bd61b59520cb5656d64aca96b26b68d909bb44ed29ed546f2d229499325266d4d692b0a5c38b991b8c4caa9d45428285a58d90a8216342e095325c40b88a6744e90a11963142f2951932a665617b53644b5a656d4c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible2Modes.m373.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 15 52 0x36306d8d37929065222b4416d0424584c52d665b1cca89ac136b0ab595b52f60a5ad6902d68852b0b7a1daca4895b05614b8717323610a14142d294358aab1b16a842c685c52a6657015ac2f206c64dd026724e90a566142c2f299a06c8d3274c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible2Modes.m373.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨106,
      wordBlock 15 49 0x168c2e0ca3416d64a6095e52d225accb632d226b68dda27694f6aa5ad6914a4c9929336a6b495082a565614b8717322f1899554a1a9515aa32a665504ae099c4540cb889b19374099d14acac6295192b2265617b42f6a99396b4cada⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible2Modes.m373.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨108,
      wordBlock 15 60 0x85aca6d4a85a94194bc52acad41b9050eaa341481a9115234b656123427485592b425accb63990b358ca91956b35bc6ed14b4ad22876929325274c9399b535aca8415292a565620dc6285050aaa50d4a8c2b4858d2a665704ce22a066c64dd0295958c4b58e5444ac83640b5ae56f4c95 ++
      wordBlock 15 4 0x50d0a6621c22da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible2Modes.m373.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨112,
      wordBlock 15 49 0x4a262a025b38b7aa6294d9c9bd546aa9032d2a5ec4d6f1bb44ed2b5aa5034c0599b535acb071b8c4c1c98453a8a943582b0b1a54f4aa32b5258d4b8897914c6aa5696b1c28385e9287a5474acc959c5014d91a8055ad7081a56f4c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible2Modes.m373.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨113,
      wordBlock 15 41 0x278a95cc50d61d1152035bc6ed13d928da51bcb5a0a84158c2c1c98394a82c1585470b161714a9e99d85c413a4295a5ac108d614342f4943d2a3a5664cd5280a5ec8d91a8065ad908161034c90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible2Modes.m373.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨114,
      wordBlock 15 49 0x158494432a61314a6ce5052a3454a42dac99993580a9195b44c0ca3656b443b49ad85420a94958c2c1c9839308a94352a0a5456a842b5858b2a665504c152852540cad6179134326c6531aa9595ac108d6142c2f485eb3354a02cc90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible2Modes.m373.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨115,
      wordBlock 15 42 0x14a42dac843d3065302a7b4876454a4b84178c4c1ca54215042c69533338a67614292c6a5c40bc89b19374498d53a4274c52b4b0a56b1428685e52b32654ccd1280c5ed14032d695ad9081a56ccada⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible2Modes.m373.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨116,
      wordBlock 15 51 0x56054071b913742a0a541aa9485b45087a568cda24f650a4216f43b2980b336a6b5952b2c1c6c2130727504ee4a0554a1a951582b0b1a1714a9995473388a1495032b525c40d0c9b194e90a06540f295a5ac70a1a1794a8899aaa0196b5cc95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible2Modes.m373.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨117,
      wordBlock 15 46 0x16d14cd44f649ed21da4a0699b46e693b928115286a5414a8c2a3858d283a54f4ae299d850a4a8195a92e225e44d8c9ba24e98a0654acac2985070a1a17a4a1995112b325674ca999a25ec8bda1b205ad2b5b256d4c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible2Modes.m373.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨118,
      wordBlock 15 41 0x429829113064a9027b4852b3368a84161137189d453b92815582ab54215042b5858b2b8a60a95ac2f226c64dd1274c52b4b0a56b14235850b0bd250ccacc99533344a0297b22f68a0156b5cada⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible2Modes.m373.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨119,
      wordBlock 15 47 0x9e28a1a9ba1843d3330ada27b251bcb5a216f152b2b185838b841b084c1ca0454a829515aa10ad6162c2e29547328267615032b585c40d0ca7485032a0794acad60846b0a1a17a4a8899aa5014bd928065ad908161034c90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible2Modes.m373.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨120,
      wordBlock 15 43 0x12a616b0adac95e93350b0326054f685838bc61b084c1ca0454a1a95052a2b5465504ae299c4540cb1a979134326c64dd126355032a565614ad6295112b32654ccd1280a5018bd917b43640b5a656d4c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible2Modes.m373.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨121,
      wordBlock 15 46 0x14a4421e4f68b48e1d94c0599b45838b0897084c1c98453ba28155286a5416a8c2c695332b8a60acca399c533b0b88179134326c64dd1274852b4b5896b1c2f2959930a6654ccd199aa5ec8bda2805500cb5ad6b64206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible2Modes.m373.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨122,
      wordBlock 15 56 0x5302522cac0a97285d92b8657315483742a0a541aa8d15290a6456d14b639b445480dda2d235ad5281a602cc9399b535aca84152b341c6e31408a94352a0a5461634a9e95413056651cce22852540cad49a195032a5654ad2d6285070bd25671b205ad7081a56ccade⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible2Modes.m373.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨123,
      wordBlock 15 43 0xb568a90276c4f690a5666d1a0e37186e69608ac155aa1283a54f4aa395c53388ad617112f226878d8c9ba24e98b0a56b04235850d0bd250cca8e959930a666a94052f645ed0d91ad6c840b081a56d4c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible2Modes.m373.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨124,
      wordBlock 15 55 0x10a6210eccdd2b090dd0a0f14882a025465367281d5206b4416d12dac85ab3330ada17b14c0c9da546d2d23852b0ed266d4d6c281c5420a94958c2c1c9839308a751502aa50d6a842c59947338a67614292b585c44bc8a95a5ac708d617a42f599aab5ae102cc95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible2Modes.m373.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨125,
      wordBlock 15 55 0xa0b940b299a85852898a80968e2d9c5bd53b0279152910aae1b143a2950c5814b4a9ade376898153b4a7b251b4a37a1d94adc2a526838dc6260e4c2298553a8a95085410b1a1714a9e2b5258d4b8817914c6a9d2140f295a85e50bd25671405280c6c8d4034ade⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible2Modes.m373.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨140,
      wordBlock 15 55 0x12d9a6d542b3868d0dd252f14a92a32b4556caada284e9298e541ca8b969d2d7a5b1cc1a9b2a55a4b48a7b55a452930a9495852c1c5cd4d071a234ea2a50d60acc2399465414b1a97112f2a6878dd1a74e5034a10d631c234985732aca0317b54c9ca0156b5c203⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible2Modes.m373.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨141,
      wordBlock 15 52 0x9838b656123427494c72d3a5af4c889ac13654ab615b52e449ec94272d205ad10a421d943b5940d29326b6140c2a105838d061a234c1ca1794a32c1558d8b54215042a328585414b881a1e37469d21423295e585908d2141ca1e2f6499394034205⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible2Modes.m373.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨142,
      wordBlock 15 46 0x260e4a9884e9298e545cb5996c135826ca95204ed29ed56262d68852135b0a0715852e6a6c21307261552a0a54560aac6c94472a64a8195ab2f2a6c64dd1a6355086a5656b04a88280c5ed4d90264e5006b5b2102cc90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible2Modes.m373.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨143,
      wordBlock 15 48 0x37145a21316279586c12d325accc1a9b445a413dac3b2949935a66b615292c1c688942f29505844b1b16a8c2a095325414b1a97112f2a6c64dd126745034a079423295e8465286a65494052f645ed4d91264c4c9ca0196b4c206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible2Modes.m373.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨144,
      wordBlock 15 47 0x1087a1234a6396b3306a6caa96985210eca6b5952b2b065838d842750502aa1794a82951582ab089635c22285412a6660acc229847328ca1595032b566c64dd1a748503ca10d4acad6384652a2265594032f646c813274206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible2Modes.m373.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨145,
      wordBlock 15 46 0x21aa148884e9298e60d1691949d35a66b615292b065830dcd260c4ee8a50d4a829515aa30a8e511caa02a0656acb1a1711343c6c64d8d1ba2374698c933a2959585908d250f4a8828065ec8d91264c5ad2b5b21034c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible2Modes.m373.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span373 : AlphaIrreducible2Modes.m373.Ranked models[1]! AlphaPrefixes.p311 30 60 :=
  (((((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p311) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p311) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p311) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p311) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=34) (ids:=AlphaPrefixes.p311) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=AlphaPrefixes.p311) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=36) (ids:=AlphaPrefixes.p311) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=37) (ids:=AlphaPrefixes.p311) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=38) (ids:=AlphaPrefixes.p311) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=AlphaPrefixes.p311) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=40) (ids:=AlphaPrefixes.p311) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=41) (ids:=AlphaPrefixes.p311) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=42) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=44) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=45) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=46) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=47) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=48) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=49) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=51) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=52) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=53) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=55) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=56) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=57) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=59) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible2Rows1
