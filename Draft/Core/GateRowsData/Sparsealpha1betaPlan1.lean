module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan1

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes364 : Array Nat := (wordBlock 8 60 0xc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1c10000 ++
      wordBlock 8 60 0xd00000000000d000000000000000000000000000000000000000000000000000000000000000d000000000000 ++
      wordBlock 8 8 0x0).toArray
def d364 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x1000000000000000000000050 ++
      wordBlock 2 60 0x20020000000000000002000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b364_0 : List Nat := wordBlock 24 18 0xcfbb13be2e72b542695ce19a4b29dd4273b7399d95399d413988403987b4397d99397cf13188082947c7211f3818c6e310b58908807d
theorem h364_0 : d364.checked b364_0=true := by decide +kernel

def bad364 : List Nat := b364_0
theorem ok364 : d364.checked bad364=true :=
  h364_0

def codes365 : Array Nat := (wordBlock 8 60 0xe100e100000000000000000000000000e100e100e100e100e100e100000000000000000000000000e100e10000000000e100e100e100e100e100e1 ++
      wordBlock 8 60 0xe143e14300000000e143e14300000000e143e14300430043004300430000000000000000000f000f00430043004300430000000000000000 ++
      wordBlock 8 8 0x430043).toArray
def d365 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 6), .empty, .directed (.high 1) (.low 1), .directed (.low 6) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark,.mark],[2,49,14,14,14,14,14],(wordBlock 2 60 0x445555554444445555554455444444 ++
      wordBlock 2 60 0x552255225522666655557766665555 ++
      wordBlock 2 8 0x5566).toArray.map (fun i => commands[i]!)⟩

def b365_0 : List Nat := wordBlock 25 60 0x18df4d8c6f7a0637bca31b32d18d43a8c679cc63277631930518c4818c5f92c62fc7a317da318beca8c5cda462e5ba3168db18af118c54dac62a56a313d4514c9dd8a5fbcc52e87629739914b9c98a5a60c52d1b6295e2314aa098a5256c527d46293e87149f0b8a4f7ec5267d62933431494a08a4a22c5227862908630c9545064a80c3253fc191f460c8a8d064523831fe3c18f4f20c751d0637e7831bdec18d4ca0c5fc2062fd68317e0c18bece0c5a51062a7a83152bc189ea6 ++
      wordBlock 25 40 0x80793ebfb6a25dce192e63be972b964395cb15cabab2de29ab6ef50db774acdbb7e2adda9cb6ecdc2b1e017584aa12c214b95f9429afc9af57a177ab0d49951b562a8c035146003c9fe6654e9c08271dc7928847c8c0d5e42ec459cdbaf8e5ad3872799f393c899b3e7f0d6b5ba6b4565318842929c79485de503a0825
theorem h365_0 : d365.checked b365_0=true := by decide +kernel

def b365_1 : List Nat := wordBlock 26 50 0xc77d7bf1d165fb78c1d2dbe5fcaa847dea9f1cf969001a59d03e881ce3a203df67d8a0d1f5e7e462a55f588f381623cded88c8a3608fe8d82164360782ad81dd1d607026581bf25600fb5580093d5e8c03d7a2d455e730255d3df552639c13dd6134f758393dcb584e13ee9384cac4e08f7937ef604df922937e2924b1b2d12c4c8c4a3254928c8b849eece123ac7c45de4a50745d941361850459dd41164d501ea11
theorem h365_1 : d365.checked b365_1=true := by decide +kernel

def bad365 : List Nat := (b365_0 ++ b365_1)
theorem ok365 : d365.checked bad365=true :=
  (PointBits.Chart.checked_append _ h365_0 h365_1)

def codes367 : Array Nat := (wordBlock 8 60 0xe1e10000e1e100e1e4c800e1e4c80000e1650000e1650000000000000000000000000000000000000000000000000fe100000fe10000 ++
      wordBlock 8 60 0x65000f0065000f0000004700000047000f000f000f000f0065000f0065000f00650065006500650000006500000065004700650047006500000000 ++
      wordBlock 8 8 0x0).toArray
def d367 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero, .directed (.high 2) (.low 2), .different (.low 2) (.low 5), .different (.low 1) (.low 6), .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x900906c06c00b00b000000000000000000440440 ++
      wordBlock 3 60 0xc20c20060060820820c20c20c30c3003003183183000 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b367_0 : List Nat := wordBlock 24 60 0x425b67425aa34259df4258574257934256cf42560b4253bf42537942533342533042532d42532a4252a740917e40781e406d663ff77e3fecc63a278037fb0137c47b37bcd3356b79327ecd31bd6b31897931896f314ebb314c6f30b5652ee3d72ec3af2e835f2e587f2bd7f128863528826124661323a30c23408323404b233dff233d3b233c77233bb3233a2b2339d72339672338a323373923373723373423372f23368f22a7ef1f26bd1caf0e17f3c80e7d3c ++
      wordBlock 24 40 0x84a95a84a7d284a70e84a6e484a64a84a59584a59484a59084a58f84a54080aac080950a808bda7f65db7d08237c39f77c24877bcec77bb95778f33978eea174437d5cc62352fe904ed7734ea9f34ea55b4e12584ce6704ce424483900462095460e6a460e6445de3f45d9a74549b744abf14294cd425bd7
theorem h367_0 : d367.checked b367_0=true := by decide +kernel

def b367_1 : List Nat := wordBlock 26 60 0x59af425572e4a54c4f6952e4e55448d754a03eb4eae7e9372e684d659b51dab8d471fc651c6e2d4604465101edd4051ef8fb19673cd8d00f2e4873cb3290e48ea038df9cce1d9313870e90e1bc43386e370e12ea137a7b74ddbec1376a904dda93137679c4dad0c5361e788d71f733562e48d589db355d150d56991347c200cf8d99324ea2cc9250132468f0b56c18285ca5c8c4c0d22fad708bd16322f45788bb6b222ecb7888f89f219b758853d0221378a484af7a212b7c884ace8212ae9884aae2 ++
      wordBlock 26 29 0x30b186fbb74d4ae0e267b41e29eb34918a78b85295f9349f2b8ca7893c2937f12a4df7b290522823c59498f155d622ac4985e77820ec82a801e9960078197a765d5d7370274264e9c211376dc0e4d8af591615634183e30c5d56f39746ccd
theorem h367_1 : d367.checked b367_1=true := by decide +kernel

def bad367 : List Nat := (b367_0 ++ b367_1)
theorem ok367 : d367.checked bad367=true :=
  (PointBits.Chart.checked_append _ h367_0 h367_1)

def codes371 : Array Nat := (wordBlock 8 60 0x870087008700870043004300430043000f000f000f000f00e100e100e100e143e143e143e143e100e100e100e100e100e100e100e100e1 ++
      wordBlock 8 4 0x0).toArray
def d371 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.high 1) (.low 1), .directed (.low 5) .zero, .directed (.high 2) (.low 2)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 3 60 0x24930c30c28a28a2cb2cb208208410410208208208208 ++
      wordBlock 3 4 0x249).toArray.map (fun i => commands[i]!)⟩

def b371_0 : List Nat := wordBlock 24 60 0x4fc0334f18684e83e04a69704926d4486f68485c384810f84810a448105e415cd540bbdd4068be402d59402c873c0ce53bad083a96ff3a8c473a6c1f3a56af3a565b395d4538e60c383435368dad3626fd3590df32710d2fff552c4b952be4e52b6d472b4ec72b4e812b4d3128933428514e284e0627df91278827263bb82507a71e72781e52501e3ce01e32281e31fe1ca42f1c24ac1bf8f71b822d1b808913463f1286e7105579104ac1104009101fe1101f9b ++
      wordBlock 24 21 0xbf9e33b5dbce9238ae62cf7f62055961bb156157995faddd5da0a55ca6175c74695778fd56da25567e6f564ef1564cc1564c3554beb854ab8854604852b006
theorem h371_0 : d371.checked b371_0=true := by decide +kernel

def bad371 : List Nat := b371_0
theorem ok371 : d371.checked bad371=true :=
  h371_0

def codes373 : Array Nat := (wordBlock 8 60 0xe1000000e100e100e1000000e1000000e100e100e1000000e100e10000000000000000000000000000000000e100e10000000000e100e100000000 ++
      wordBlock 8 60 0x69e16900870000008700870087000000870087000000870000000000000087000000000000e187000000000000e1870000000000e100e1 ++
      wordBlock 8 8 0x69e169).toArray
def d373 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 3) (.low 3), .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 2 60 0x101110101110110000000011001100 ++
      wordBlock 2 60 0x3720222022020002000600060011 ++
      wordBlock 2 8 0x37).toArray.map (fun i => commands[i]!)⟩

def b373_0 : List Nat := wordBlock 26 60 0x4f62f053c88e54f17e6d3ab75b4df92cd1dc29b476e5ad1db8c342f20bd0479ed40f8f6903d88840db56cfba3a73ee66ccfb98fd3add538e747e439baa60e69f8b39a717ccb07cd32a9e04ca318832164f8c78d9831e364cc72d1e2b93af4adb8aa2a41e84a9079e2a246d4a846ad244d58490093b230e28c883ec5220f4847631611d4150474dc9d1afeecc6bfbad1ad6b8c6ac4d315d352057023b151eef052a45114a8dfc426f5b107652c3a94380e2ec3838b7c60ca7694213a90083be201e5121 ++
      wordBlock 26 18 0x91a27de455dd78bf33722f81d47ceac59f31506688f9dda1f4406857f498f5507628006d73840a5b6fc695566325557a29555dfe4ff4e653dbfc3
theorem h373_0 : d373.checked b373_0=true := by decide +kernel

def bad373 : List Nat := b373_0
theorem ok373 : d373.checked bad373=true :=
  h373_0

def codes375 : Array Nat := (wordBlock 8 60 0x4300430043004300000000000000000000000000000000000000000000000000e100e100e100e100000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d375 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x2222000000000000111100000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b375_0 : List Nat := wordBlock 23 12 0xc696c77cc3ceef5725bddb1aa801b4d855e892d04b2c776ea00ec72da97df192f1b2d
theorem h375_0 : d375.checked b375_0=true := by decide +kernel

def bad375 : List Nat := b375_0
theorem ok375 : d375.checked bad375=true :=
  h375_0

def codes383 : Array Nat := (wordBlock 7 60 0x10c0430000000010c04300000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d383 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0x50500000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b383_0 : List Nat := wordBlock 23 3 0x101c7253feb69b2fac
theorem h383_0 : d383.checked b383_0=true := by decide +kernel

def bad383 : List Nat := b383_0
theorem ok383 : d383.checked bad383=true :=
  h383_0

def codes385 : Array Nat := (wordBlock 7 60 0x11c065011c065011c065011c06500000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d385 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x212121210000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b385_0 : List Nat := wordBlock 22 6 0xe1dc5f77c07d58171f0ceb403298bb06f
theorem h385_0 : d385.checked b385_0=true := by decide +kernel

def bad385 : List Nat := b385_0
theorem ok385 : d385.checked bad385=true :=
  h385_0

def codes389 : Array Nat := (wordBlock 7 60 0x10c0430000000010c0430000000010c043000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x10c043).toArray
def d389 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0x50505000000000 ++
      wordBlock 1 4 0x5).toArray.map (fun i => commands[i]!)⟩

def b389_0 : List Nat := wordBlock 23 6 0x2fbc5acb061e832662c14a7d447109c9164
theorem h389_0 : d389.checked b389_0=true := by decide +kernel

def bad389 : List Nat := b389_0
theorem ok389 : d389.checked bad389=true :=
  h389_0

end Seven.GateBits.Sparsealpha1betaPlan1
