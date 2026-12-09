module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan4

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes613 : Array Nat := (wordBlock 8 60 0xc10dc10d000dc10d000dc10d0065000d0065000dc10dc10dc10dc10dc10dc10dc10dc10d000dc10d000dc10d0065000d0065000dc10dc10dc10dc10d ++
      wordBlock 8 4 0xc10dc10d).toArray
def d613 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .directed .zero (.high 5), .empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x448484b8b8444444448484b8b84444 ++
      wordBlock 2 4 0x44).toArray.map (fun i => commands[i]!)⟩

def b613_0 : List Nat := wordBlock 22 60 0x5d2a6d51e615471194819e50e44d42d974f221d3a9d24b91ed1c7814285e8e08c037c074de15236f6e0db7fa31ee38a993d2a3de89866f23533c6e0481b79786c1d91b00806be361a550066fbc198584653fb194c1864a38174f64588d11600d05782a15de5c5634d15889c54d4a1522045475b14f724426000f3d143be0b0eb7dc3acd10e10f4381f10dabe4361670d7c6c35eb90ce4d42130004267000b8e00171c002fc ++
      wordBlock 22 40 0xe7bcb7905b5de449b6cbd0d6bb5749c0bcff53b1d771c7555b18c5bc62903062e2ba0246e5143b5a396aa92da96ff29a53fa684269349ea4c1a28686a9d493637ae988196a2022484b6120a8a780e99e0240980538e0120479ca01c4ca56d1205ad81663d7158ec026340e98c677
theorem h613_0 : d613.checked b613_0=true := by decide +kernel

def b613_1 : List Nat := wordBlock 23 60 0xa5fbeb4bd0ca933f2d25e22a2a0733efdb274840ce8e589c86a1372dde6ae9bcd4d239a97fb34df9269ab3cd270c9a37e5345ef265244cc934f9906773208566218e4c395998706730dcfa61b86cc33fd9673432ae7be55bd1ca6ee79492c7288f7e510c9c988188fe25d1d890e3b11ec638b68c690117b6ba2f4bc44a1718816bb0f974a1ee07c26033830ccb0165f602bb14033f98063bcfcc02df95eabf0a747d7ed4f7ccd9e6e8e3cdd19 ++
      wordBlock 23 40 0xbd18c77a2dbaebb23dd56e2ba1b89742f6ae794b5ced09b9d5dd72772ee417fdc8115b6f0f56acc8eccb14d98c5fb2cdb763acd6c5016d89790b11f0d623bcec3811586a95b0d40561a5bec346e583853b06bad604b3ebf6a5d7eaceaef97f594232af22555bec5aae75f55c652a251dd44a36
theorem h613_1 : d613.checked b613_1=true := by decide +kernel

def b613_2 : List Nat := wordBlock 24 49 0xba84acb7825caac82aa93fa3a4ee74a3b0ef8828e685ffbd83cd00821c0a821bf576e5c2754de374b7cf73df5473df31714ea370ba4c6ceae66c3dab6c3d81641b4d63132962a6be62a29d6271c06226b862013461ff4a61dbb061d9c661201c6112b66111c160f8ae60d57660d32a60c7df60c46d60baaa5fb19f5effff5efde45efcef5efc5c5efbfa5ecda85ea8245e99c9
theorem h613_2 : d613.checked b613_2=true := by decide +kernel

def bad613 : List Nat := (b613_0 ++ (b613_1 ++ b613_2))
theorem ok613 : d613.checked bad613=true :=
  (PointBits.Chart.checked_append _ h613_0 (PointBits.Chart.checked_append _ h613_1 h613_2))

def codes615 : Array Nat := (wordBlock 7 60 0x19400d003400d003400d0194065019406500340650034065019400d019400d003400d003400d0194065019406500340650034065 ++
      wordBlock 7 4 0x19400d).toArray
def d615 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x466666444464644646666644446464 ++
      wordBlock 2 4 0x46).toArray.map (fun i => commands[i]!)⟩

def b615_0 : List Nat := wordBlock 23 60 0x98ae09315a8a61b55cc342e90cd691d88f61ee07bf2bd579ba32dd2bb9a63b2b4090763aee2c62901831713061bc534212a4d2793a926a7515843829084ef7d09d5ca139c442732684af2d09552a129b04252fe713294e260918f5c5318cee4387ec858ae90b0ca21606e42be9084b489095fe212ad642536047add88f02e11de7223ba984772208d006119e222339f84670e06bac40c9470187b8429ee483f4c906726a026194026d1002780 ++
      wordBlock 23 30 0x3081afe0c46dbec75d7d6c46f8c585f1664be25e57be222f7b1e5e8833bb032573b426e3c355913aeb2219f621722c41a3587aa9b0f17f617f76c2ef9d6788daae3295128da69d6c4d1bf299024731fc0263852cc5981
theorem h615_0 : d615.checked b615_0=true := by decide +kernel

def bad615 : List Nat := b615_0
theorem ok615 : d615.checked bad615=true :=
  h615_0

def codes625 : Array Nat := (wordBlock 8 60 0x87000000000000008700870087000000870087008700000087000000000000008700000000000000870087008700000087008700870000 ++
      wordBlock 8 4 0x870000).toArray
def d625 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x40545440405454 ++
      wordBlock 1 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b625_0 : List Nat := wordBlock 23 12 0xc881877328cea4e5e4f73a69ab3291c433e06de0c0833773b5de1836f028a0b04559c
theorem h625_0 : d625.checked b625_0=true := by decide +kernel

def bad625 : List Nat := b625_0
theorem ok625 : d625.checked bad625=true :=
  h625_0

def codes631 : Array Nat := (wordBlock 8 60 0xd000dc10d000d000d000d00870000008700000087000000870000c10d000d000d000dc10d000d000d000d00870000008700000087000000870000 ++
      wordBlock 8 4 0xc10d000d).toArray
def d631 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed (.high 5) .zero, .directed .zero (.high 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x22e22210101010e222e22210101010 ++
      wordBlock 2 4 0xe2).toArray.map (fun i => commands[i]!)⟩

def b631_0 : List Nat := wordBlock 24 60 0x61c89a61b4e35f2c675e5f295e39a55dbc705dac715c4ea95b4abb5aed845a9d355a8a7359be23579f3357542b566b2c564afd51f22e51b9e84ddf354da8154ce1c24c83f84c4fef4ac6054a1dbf4a0afd484bf247f8d244299443cbca3b539f3b40dd39198f38be503784533467e233a1ab32f36f31c0352ea1ac29758c26e25721f9871edfc41edd161c78ac17524914d6fc0fba570fb24d0e03f707e33307ddd706e5d5069a870580ce007d4a0062fc003ffc ++
      wordBlock 24 6 0xc6055bbf629cb20a5563628a632a4462403b
theorem h631_0 : d631.checked b631_0=true := by decide +kernel

def bad631 : List Nat := b631_0
theorem ok631 : d631.checked bad631=true :=
  h631_0

def codes633 : Array Nat := (wordBlock 8 60 0xc10dc10d0087c187c10dc10d000000000087000d000000000087000d0087c187c10dc10d0087c187c10dc10d000000000087000d000000000087000d ++
      wordBlock 8 4 0x87c187).toArray
def d633 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 3) (.low 3), .directed .zero (.high 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xcc6ecc556455646ecc6ecc55645564 ++
      wordBlock 2 4 0x6e).toArray.map (fun i => commands[i]!)⟩

def b633_0 : List Nat := wordBlock 23 60 0x5777e8948529199c222750343f30e7a6a3cf43e697ebf62a6476535bf09a8e31151ca223308380fdc6375d8b7538156ee82966a82f0b80508150923dc1039bc2008b83d3740712600d43a819f14032b660610080bd5081714002bcfc050d5c09c74412e2602498a046d9008a390108a201f44103c2fe073af40d49c817b3b02e122057de80a65c01384b024b12044b1c07d4d80f16401aa2e031ea805c8f009cd101141e01f5280317e003ffc ++
      wordBlock 23 40 0xb240e56436c2c7dc9d8e82cb1135961ddf6c1653d82c92adf1f55b4632b605a56a31ead1c5959a2a2737494e161d9a1e3f335af6645d04b4cc79699812b0faa545d24a7e9c93aacd270ba64d813c99d6592efc32553324844f48e440919d3121bea2423754839ae901d48e4663dc5f28378453
theorem h633_0 : d633.checked b633_0=true := by decide +kernel

def b633_1 : List Nat := wordBlock 24 41 0xb5a129a6406b9e876f871cf0834a44779ea975bf63702a916f318d642f27633ae463282962e50862a4aa60e2a460cf8960aa5e60979c6084da60272960271b5fce555fba9e5f708b5f3af35f28315f0e215ec1ed5e88b25dd6be5dc3fc5d96c25d29235d139e5ca5a45abd1e5a97a859b4605991d5595696593334
theorem h633_1 : d633.checked b633_1=true := by decide +kernel

def bad633 : List Nat := (b633_0 ++ b633_1)
theorem ok633 : d633.checked bad633=true :=
  (PointBits.Chart.checked_append _ h633_0 h633_1)

def codes658 : Array Nat := (wordBlock 8 32 0x87000000000000008700000000000000870000000000000087000000000000).toArray
def d658 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.run],[2,14,14,49,49],(wordBlock 1 32 0x40404040).toArray.map (fun i => commands[i]!)⟩

def b658_0 : List Nat := wordBlock 19 3 0x1c863743fb59eaa
theorem h658_0 : d658.checked b658_0=true := by decide +kernel

def bad658 : List Nat := b658_0
theorem ok658 : d658.checked bad658=true :=
  h658_0

def codes764 : Array Nat := (wordBlock 8 32 0xc100c100c100c10000c100c100c100c1).toArray
def d764 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 1 32 0xffff55aa).toArray.map (fun i => commands[i]!)⟩

def b764_0 : List Nat := wordBlock 20 6 0xb83659ef198a4840979804bcc02894
theorem h764_0 : d764.checked b764_0=true := by decide +kernel

def bad764 : List Nat := b764_0
theorem ok764 : d764.checked bad764=true :=
  h764_0

def codes833 : Array Nat := (wordBlock 8 60 0xe143e14300000000e143e143 ++
      wordBlock 8 4 0x0).toArray
def d833 : Chart :=
  let commands : Array Action := #[.directed (.high 1) (.low 1), .directed .zero (.low 5), .empty]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0xaaaaaaaaaaaaaaaaaaaaaaaa44aa44 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b833_0 : List Nat := wordBlock 24 6 0xc3655daf5ebb947c8a3e4c4e1fac2317048a
theorem h833_0 : d833.checked b833_0=true := by decide +kernel

def bad833 : List Nat := b833_0
theorem ok833 : d833.checked bad833=true :=
  h833_0

def codes845 : Array Nat := (wordBlock 7 60 0x86021808602180000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d845 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 1 60 0xaa000000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b845_0 : List Nat := wordBlock 24 3 0xa773df85fe007568c9
theorem h845_0 : d845.checked b845_0=true := by decide +kernel

def bad845 : List Nat := b845_0
theorem ok845 : d845.checked bad845=true :=
  h845_0

end Seven.GateBits.Sparsealpha1betaPlan4
