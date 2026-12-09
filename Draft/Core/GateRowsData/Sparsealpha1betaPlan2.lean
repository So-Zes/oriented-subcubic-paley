module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan2

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes391 : Array Nat := (wordBlock 8 60 0xe1e1000000000000e18b000000000000e1e1000000000000e18b0000000000e1000000000000e1e100000000000000e1000000000000e1e10000 ++
      wordBlock 8 60 0xf000f0000000f00a900a9000000a9000f000f0000000f000000a90000000000a90000000f0000000000a90000000000a90000000f000000000000 ++
      wordBlock 8 8 0xa900a9000000a9).toArray
def d391 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 4) (.high 4), .directed (.low 6) .zero, .directed (.high 4) (.low 4)]
  ⟨[.tip,.mark,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x900000a00000900000a000040000240000040000240 ++
      wordBlock 3 60 0xc30031040040c30030040001000c00040001000c0000 ++
      wordBlock 3 8 0x104004).toArray.map (fun i => commands[i]!)⟩

def b391_0 : List Nat := wordBlock 24 60 0x55408f55369d54c019547d63547cd4547b4c547a885479c44d01bd4416e840b26d3ccda03ccd9d3cc8413cc2e83cc2e53cb82d3beb3b3a9ad93a8ac539d18b39d18839d18539d18232f63d32f5b1328d1032677e325fd73191643182cb318161317fd9317f15317e512e4567293a21281dbf26ac28269c19269c142696bd2696b826915c2524471ddba71dd0ef1cfe9d1cfe9b1cfe981cfe931c19931bce6f1b4df91a4d8d19b74518dbdd15d40015ae6e14d854 ++
      wordBlock 24 40 0xde443ec9ca80c9c5e9c9bfc8c96cffc96ab0c967a3c953abc94fd9c93e3b8d31cd8cf8518cf80b8cad1e8c9b858c3cbd8c3bea8c3b358c3a718c39ad8bc01d8a9fe6805dce79aaf9786eb7786eb17869557863f978594778594177b020740e7e740922739d4b739d4a739d46739d45558bb3555c64555c10
theorem h391_0 : d391.checked b391_0=true := by decide +kernel

def b391_1 : List Nat := wordBlock 26 59 0x2d71117a668cda7a7b85926b72a485c18921301228c3f989467e624f9d17d49ef5edd3bd7b6e3c591bfd163f63bd8fb35d63c74558e41ad62ce7418b143e628f8918a1d496206b2581ef675d3194d747b2f5cfeae573be585ca66a16f93d45bb2f916e80c05b96cb96d851458d780d50bb595160be9452d3a51449b93bea7b4ed50cd3b090f4ea226539882d4e3c7953879154e059f5352ed74c126452615b046f60c507df4541c8ec5071e554034170e97e2b3a2b49ce89d1338faa7ce20697
theorem h391_1 : d391.checked b391_1=true := by decide +kernel

def bad391 : List Nat := (b391_0 ++ b391_1)
theorem ok391 : d391.checked bad391=true :=
  (PointBits.Chart.checked_append _ h391_0 h391_1)

def codes393 : Array Nat := (wordBlock 8 60 0xf000f000f000f000f000f0043004300430043004300430043004300e100e100e100e100e100e100e100e100000000000000000000000000000000 ++
      wordBlock 8 4 0xf000f).toArray
def d393 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1), .directed (.low 5) .zero]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x333333222222221111111100000000 ++
      wordBlock 2 4 0x33).toArray.map (fun i => commands[i]!)⟩

def b393_0 : List Nat := wordBlock 23 60 0xb514cf66988ecad7fd8da89ad9aa35196668d8d6514168a1b5f7434b3e8684bd0616ba0818b366016680decc265596ef332ae40e55c57ca39c394323b202f96375d742d13e7d6552fabfb5f5708bea4717d2a42d703f9a4d243474b6673d38c4d6557f5af2fbd635f7a3abe10b174bf6ae71155bbc4cb6d61d6da822da52d5aede8ada6f11fcaea1ec253fdf327fb8ecff6a69feb2b3f9c266704dcbdd0f17ac102f57245ea0f0bcdbf118c57 ++
      wordBlock 23 12 0xc06f397d534afaa545f0231bd49af73e8aedfefadbb5a1b694996d146ada1dcdae7c1
theorem h393_0 : d393.checked b393_0=true := by decide +kernel

def bad393 : List Nat := b393_0
theorem ok393 : d393.checked bad393=true :=
  h393_0

def codes397 : Array Nat := (wordBlock 8 60 0x650000006500000065000000000000000000000000000000000000000000e1000000e1000000e1000000e100000000000000000000000000000000 ++
      wordBlock 8 4 0x650000).toArray
def d397 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x202020000000000101010100000000 ++
      wordBlock 2 4 0x20).toArray.map (fun i => commands[i]!)⟩

def b397_0 : List Nat := wordBlock 23 15 0x188278f0fa39dde309bbbb5b60c862c165e572dd6ae26152aaa4e54fedc8a709912dea7e5054830278bdcee
theorem h397_0 : d397.checked b397_0=true := by decide +kernel

def bad397 : List Nat := b397_0
theorem ok397 : d397.checked bad397=true :=
  h397_0

def codes399 : Array Nat := (wordBlock 8 60 0xe1a90000e1a90000e1a900000000000000000000000000000000000000e100e100e100e100e100e100e100e100000000000000000000000000000000 ++
      wordBlock 8 4 0xe1a90000).toArray
def d399 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x606060000000001111111100000000 ++
      wordBlock 2 4 0x60).toArray.map (fun i => commands[i]!)⟩

def b399_0 : List Nat := wordBlock 24 36 0xb9d64bb4b53fa9ddbca8d720a368b4a054e06458ab61f8ce61f5f6615f215ee1de5d2f235bced1593b9b5835db5835254d7bc84cc2f54be7364ab7754ab60932198b29947419907906ff3106f47905b3b005a39c04188b04132f00fde100ed3300d2ff00cf3900921800797c
theorem h399_0 : d399.checked b399_0=true := by decide +kernel

def bad399 : List Nat := b399_0
theorem ok399 : d399.checked bad399=true :=
  h399_0

def codes581 : Array Nat := (wordBlock 7 60 0x3400d0000000010c043003400d003400d003400d010c0430000000003400d0000000010c043003400d003400d003400d010c043 ++
      wordBlock 7 4 0x0).toArray
def d581 : Chart :=
  let commands : Array Action := #[.directed (.high 1) (.low 1), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0x665544666666445566554466666644 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b581_0 : List Nat := wordBlock 23 48 0xc9055381a0e6f7888dea7f3bcc553798176eeeca5dcd80b5acb769b9cec6547d618bbac16ab4fb89687fbd50552e99ccb52ee51656c16ca434393bc67277126301493e56be7b9db0f7378db9685b7250168548ecb60418656c300f445fd56abcc8017986d2e01565b89288e5d64fdc071f7ed33efb5a64332cb85879701df2dffea38e80c6050707aa5c
theorem h581_0 : d581.checked b581_0=true := by decide +kernel

def bad581 : List Nat := b581_0
theorem ok581 : d581.checked bad581=true :=
  h581_0

def codes583 : Array Nat := (wordBlock 8 60 0x470000c165c100c165c100000d0000000d0000c10dc165c10dc1650047000000470000c165c100c165c100000d0000000d0000c10dc165c10dc165 ++
      wordBlock 8 4 0x470000).toArray
def d583 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .directed .zero (.high 5), .directed (.high 5) .zero, .empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 3 60 0x71b20b20b69b69b28828871b71b20b20b69b69b288288 ++
      wordBlock 3 4 0x71b).toArray.map (fun i => commands[i]!)⟩

def b583_0 : List Nat := wordBlock 24 60 0x9692f29045b88e0ff988a39885d88d85d7677e11fa7a677c75b4e075b2f66da2f16da0a5656b706545ad64fa5861e6a761672d61571961515c610c125f90a55e3d795d2d135d1fad5d14335c899f5a983b58147356ec9e55bd8b554158554032527f705259ec5153504d76b34d6ea94d6bce4d49294a993b49779b484ab74672b5460229440adc43d6b343d4c942584540504d4005453ebe7e3eb89b3eb64f3df80d31e491293c4d212a3218f26110951908cdf3 ++
      wordBlock 24 12 0xc2cb0ec22c5ebb7fdfbb491bb41fa8b41f7eacd561ac7bf9a57faea57f999e26659e2642
theorem h583_0 : d583.checked b583_0=true := by decide +kernel

def bad583 : List Nat := b583_0
theorem ok583 : d583.checked bad583=true :=
  h583_0

def codes589 : Array Nat := (wordBlock 8 60 0x8700870087000000870087000d000000870087000d00000087008700870000008700870087000000870087000d000000870087000d000000870087 ++
      wordBlock 8 4 0x870000).toArray
def d589 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x444544654465444544454465446544 ++
      wordBlock 2 4 0x45).toArray.map (fun i => commands[i]!)⟩

def b589_0 : List Nat := wordBlock 23 60 0xc5c7638b886f1709362dba7bf0ad17a7b9af453cdd20b7ba3d9b7453d6e8923d8b4bdb114b75b5eb2ace21d59b4ea92965518722a2f8d542982a0f4853dce9a73ae8ce74ab9ce52f39b4ee49324c8b30890e26f1e1f763c35bc733a58e57371c0da6366e8c15f0f81b78302780e0484ec085e5804022fbf795f7dfdbbe82773b5ded73e41a9fbeb40b0d588fbe992a2cf40209e7df539e93c5890208ac149155ac1d8c362ae7e055c0707a560
theorem h589_0 : d589.checked b589_0=true := by decide +kernel

def bad589 : List Nat := b589_0
theorem ok589 : d589.checked bad589=true :=
  h589_0

def codes599 : Array Nat := (wordBlock 8 60 0x250025000d000dc100c100c143c14300430043000d000dc143c1430043004300250025000d000dc100c100c143c14300430043000d000dc143c143 ++
      wordBlock 8 4 0x430043).toArray
def d599 : Chart :=
  let commands : Array Action := #[.directed (.high 1) (.low 1), .directed .zero (.high 5), .directed (.high 5) .zero, .empty, .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 3 60 0x71c69a2cb20861869a20861871c69a2cb20861869a208 ++
      wordBlock 3 4 0x618).toArray.map (fun i => commands[i]!)⟩

def b599_0 : List Nat := wordBlock 24 60 0x7f5e6e7f5e6d7f5c216324b762317e622f9460244660225c5ea5d85e605d5dcbf85c07de5a45df56d567560845524a79517acc5004064f6ffc4f6d7f4b558c4b530f4a41bb49dc4948086144c65e4177c240e0ee3f90a63e9ee73e2e5b3e2e2a3b75d2394ef6394caa371c33319c68311a163117ca2fe8fc2f30da2f0a8b2d239b2b74c02a14c129044728b8dd205fba1fd36d1f17d91f17151e51151c467b1c20c6187843179b6116ba4916b9e7158dc7104294 ++
      wordBlock 24 9 0xc613d2b3a24ea4c44da4c449a4c3239d08d48bd5b68bd5b48bd3ca
theorem h599_0 : d599.checked b599_0=true := by decide +kernel

def bad599 : List Nat := b599_0
theorem ok599 : d599.checked bad599=true :=
  h599_0

def codes601 : Array Nat := (wordBlock 7 60 0x19400000000000000000019406501940650194065019406501940000194000000000000000000194065019406501940650194065 ++
      wordBlock 7 4 0x194000).toArray
def d601 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xbffaaaabbffaaaa ++
      wordBlock 1 4 0xb).toArray.map (fun i => commands[i]!)⟩

def b601_0 : List Nat := wordBlock 23 27 0x187815afd81d5ab1e1afc749575f2aaeabf55bd8aa2a6a128936e4c35d4421ec883edf102b6212c22bedd8c7db744faf9f1efc06b1d63661cfd6a4cec13a22c1c1df231ea801a4e1c2e98a835d31
theorem h601_0 : d601.checked b601_0=true := by decide +kernel

def bad601 : List Nat := b601_0
theorem ok601 : d601.checked bad601=true :=
  h601_0

end Seven.GateBits.Sparsealpha1betaPlan2
