module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan43

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1597 : Array Nat := (wordBlock 8 60 0xd008700000000000d00870000000000870087000000000087008700000000000d008700000000000d008700000000008700870000000000870087 ++
      wordBlock 8 4 0x0).toArray
def d1597 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x645564554455445564556455445544 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b1597_0 : List Nat := wordBlock 23 48 0x11b6e82371a44c29d894cf51ebe763bbabc8d21311a4b93c4dbc772450fce701f9e06936c7327916a4f276c9e58093cc272cd73659c0ccb488f9695b75cfdaaba02fd740f2ae82a95fa33ebf4fad833d7b069fb63acd6ef6c2ddedb6bbdcf577baaf006a7600f38c065a580d2f3047ec33e7a467e218cfc805a91de3527ac6a51a4d62855ac5bd358c0d
theorem h1597_0 : d1597.checked b1597_0=true := by decide +kernel

def bad1597 : List Nat := b1597_0
theorem ok1597 : d1597.checked bad1597=true :=
  h1597_0

def codes1603 : Array Nat := (wordBlock 8 60 0xc100008700000087c10000870000006900870000000000690087000000000087c100008700000087c100008700000069008700000000006900870000 ++
      wordBlock 8 4 0x87).toArray
def d1603 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed (.low 3) (.high 3), .directed .zero (.high 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xc101c10210021001c101c102100210 ++
      wordBlock 2 4 0x1).toArray.map (fun i => commands[i]!)⟩

def b1603_0 : List Nat := wordBlock 24 27 0xb05ee0b3e340ae9af1227f21261f81274ba1900da19db831a268d1a268b20a4a92096be20bc4225ee2729a77d29cd0229cd012de5ed300cf1301fb7301fb33c19274255c85267b496e03496f34c97184f
theorem h1603_0 : d1603.checked b1603_0=true := by decide +kernel

def bad1603 : List Nat := b1603_0
theorem ok1603 : d1603.checked bad1603=true :=
  h1603_0

def codes1605 : Array Nat := (wordBlock 8 60 0xd000d00870000000dc100000d00690087c100000d00690087000d00870000000d000d00870000000dc100000d00690087c100000d00690087 ++
      wordBlock 8 4 0xd0087).toArray
def d1605 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty, .directed (.low 3) (.high 3), .directed (.high 5) .zero, .directed .zero (.high 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 3 60 0x24b2c824b84b28884b2882c824b2c824b84b28884b288 ++
      wordBlock 3 4 0x2c8).toArray.map (fun i => commands[i]!)⟩

def b1605_0 : List Nat := wordBlock 24 60 0x121192125c9516279617cbb91816c1191648194af41952fc1965be199d9b1d44a71dc8261fe9d920221f2047a31fd5f11fd6221fd6e61fd71722eaba20793920793c208bf82511442536c825add62643b52796fd27bc6527e205279c5a2bec372bfef92c4dd52e10c92efabd2f0e042f20412efd6f03d2ec03f86e03d515040d5804000f0412d03d20254463c44b94b64bba4152eb3359e3ed59f69a6114df614d1732d221334da434573b9c38c89d19ff9d8a04 ++
      wordBlock 24 24 0x84572094c7009e34409f6060a2e4c09cf8d09cfef09d08209d1770c61fd0b161c0b161d0b3b9b0eed74101b1c102dde1040a00ff4720ff5050ff5980ff62b1077f1151737121190
theorem h1605_0 : d1605.checked b1605_0=true := by decide +kernel

def bad1605 : List Nat := b1605_0
theorem ok1605 : d1605.checked bad1605=true :=
  h1605_0

def codes1611 : Array Nat := (wordBlock 7 32 0x10c043010c04300000000000000010c043010c04300000000000000).toArray
def d1611 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.run],[2,49,49,14,49],(wordBlock 1 32 0x55005500).toArray.map (fun i => commands[i]!)⟩

def b1611_0 : List Nat := wordBlock 21 3 0x4e5c430d4f6e0adb
theorem h1611_0 : d1611.checked b1611_0=true := by decide +kernel

def bad1611 : List Nat := b1611_0
theorem ok1611 : d1611.checked bad1611=true :=
  h1611_0

def codes1787 : Array Nat := (wordBlock 8 60 0xa143a14300000000a143a143a143a14300000000000000000000000000000000a143a14300000000a143a143a143a143 ++
      wordBlock 8 4 0x0).toArray
def d1787 : Chart :=
  let commands : Array Action := #[.directed (.high 1) (.low 1), .directed .zero (.low 4), .empty]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0xaaaaaa44aa4444aaaaaaaa44aa4444 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b1787_0 : List Nat := wordBlock 24 60 0x8d2b538d2b4e808bdf808bd980dc4380dc3d80e44d80e44781047581046f811489811483730dbd730dc07464c17464bb747f8d747f8774b52574b51f74cfed74cff074dd5774dd5174eabd74eab781923981923a82c10982c10483096183096283116d83116883197783197283399f83399a8349b38349ae9e9b5e9e9b639f79ca9f79c79f7c769f7c7b9f89de9f89db9fca2e9fca2b9fd7949fd7919ff2609ff25d64fc3d64fc40654ec2654ec7656f39656f3a ++
      wordBlock 24 40 0xa353eaa353e7a3e49ea3e49ba3eca6a3ecaba31ba4a31ba1a33670a3366da5510ea5510ba57940a5793da586a6a586a3a61a08a61a05a62212a6220f7c716f7c71697c7ed57c7ecf7c99a17c999b7ca9b17ca9b47c210b7c21057c43e17c43db8cb2bd8cb2b88cc2d18cc2cc8d03218d031c8d10878d1082
theorem h1787_0 : d1787.checked b1787_0=true := by decide +kernel

def b1787_1 : List Nat := wordBlock 24 60 0x51830851830b51906e519071510a72510a7551253e5125415f520f5f520e5fb7e45fb7e65fc29b5fc29a5fd2b05fd2b25fe0165fe0185ff02a5ff02c5f67805f6782619cea619cec61b7b661b7b861ed4e61ed5061fab361fab26215806215826222e66222e838bc5238bc5338cc6638cc67390cb6390cb7391a1c391a1d3934e83934e93944ff3944fb84f67384f66e84fe7d84fe788546d78546d285543b85543c8455ab8455a68475d38475cea343d6a343d3 ++
      wordBlock 24 40 0x2fa90b2fa907305f40305f4130649f30649b307f68307f6931000831000931081231081330370e30370f5b75425b75445c160a5c160c5c261e5c26205b4d105b4d125b6d385b6d3a4f256c4f256f4f40384f403b4f4d9e4f4da14f5db24f5db54fee664fee694ff6714ff66f422873422872515ad6515ad9
theorem h1787_1 : d1787.checked b1787_1=true := by decide +kernel

def b1787_2 : List Nat := wordBlock 23 28 0x22b11a45622d7654f2eca9f5e3604bc6c0d791862f230d5c53acb8a75d726562e4cad954a532a949e5c1c94b8395970c832e18fe5c9d34b93a997a7ed2f4fe65f0ae4be15f95c5952b8b350cbc5a19787
theorem h1787_2 : d1787.checked b1787_2=true := by decide +kernel

def bad1787 : List Nat := (b1787_0 ++ (b1787_1 ++ b1787_2))
theorem ok1787 : d1787.checked bad1787=true :=
  (PointBits.Chart.checked_append _ h1787_0 (PointBits.Chart.checked_append _ h1787_1 h1787_2))

def codes1789 : Array Nat := (wordBlock 8 60 0x47000000470000a10b0000a10b0000a10b0000a10b000000000000000000000047000000470000a10b0000a10b0000a10b0000a10b ++
      wordBlock 8 4 0x0).toArray
def d1789 : Chart :=
  let commands : Array Action := #[.directed (.low 4) .zero, .directed .zero (.low 4), .empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0xaaababa4a4a4a4aaaaababa4a4a4a4 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b1789_0 : List Nat := wordBlock 24 60 0x6cc85d6cc85e6cd8716cd8726ecadf6ecada74f4e474f4e975150c751511790ca8790ca57f84b47f84b18561df8561e2857cab857cae86632386631d8ebff58ebff093533b93533567c50967c50c69d24169d24467ecfd67ecfe6b00d16b00d26607aa6607ab6607ac6607a7671ee5671ee86511ad6511b06a4a4a6a4a4f6b50e66b50eb66601666601b696c2e696c31696c32696c2c65597a65597f67876667876867876b67876569a1c769a1c8658757658758 ++
      wordBlock 24 40 0x114337123a2a123a2c13507313506f18c9cf18c9cd18d73518d73315b34c15b34f1a982f1e10e41e10e51e10e61e10e81e467b1e467a215a4f215a4e23599c23599f20bee320bee21dab0f1dab0e266eb129a1f129a1f029b20529b2042488f02488f231936d319369319b77319b732b66662b66672ce765
theorem h1789_0 : d1789.checked b1789_0=true := by decide +kernel

def b1789_1 : List Nat := wordBlock 21 23 0x2772493b92a9dc964ee4bb87cd5c3e667f78d3fbc5a4b99525cc6a350151a7fb50399a81cf29f9494fcaca7e5a53f313f6979fb49bb562ddab0f1433b
theorem h1789_1 : d1789.checked b1789_1=true := by decide +kernel

def bad1789 : List Nat := (b1789_0 ++ b1789_1)
theorem ok1789 : d1789.checked bad1789=true :=
  (PointBits.Chart.checked_append _ h1789_0 h1789_1)

end Seven.GateBits.Sparsealpha1betaRevPlan43
