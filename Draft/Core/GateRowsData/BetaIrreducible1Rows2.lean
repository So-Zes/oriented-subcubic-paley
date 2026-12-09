module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows2

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0xd4d71ddac789d2e6f2ced6754a96c199b0766ea25da7476a25db9476e91e08d786b5e9927ae92b066ac3dab4c9af44ad113b446ed4c9b7192ec64bb32aed12bb46b3712cdd273761d444f515bd4d935749d823760add9c49e9a2ad347534cd5aa5b0466e689baa978216b046b440edc74d440f6085d8d33671a76aa5dbacbb1d2ecf2cdc6b3759 ++
      wordBlock 18 60 0xdad8db595b4b3b69636f6b6d6f6dad6de39479696b2d6ae32b5318d5587594b6c9d9b489796b5edadacbdab6f6b4992d91bd656f5b63d92b7691276181e595acb3ae510cca2359636c6b5b2666d205b4a9749d1e48579236b246ac99ab500b43dad244b49d2d913b8912e91acd2a75300d640f5913d856f648dda40b691a7a6aab0d6ad3c6bcca ++
      wordBlock 18 2 0x6f656d6ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m2808.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x980d666f2cc21754a90cbd835610e6a853a4153c455491656c635c18e9065ad1a32a322e8cbda3a818f34a5a8196b465af19b0766c859b23736a9cdc0b3712d444f515bd4d935681d823760add8d936702d9c485bac8d87832ce0d344355914d3053ac1658c65951a3c869a28cb3b534cd5aa439a28eaa75103d8217671a968ae6c35cdc6b3759 ++
      wordBlock 18 60 0x95b3a562e15bda56f6da4636b4b175736163d8c405b4c16d705b948db5a641dd4c435b4cd6d9364ad8f0d66a33d4a2352a80d6b43b610f6885d9419b286b4c8c0ba34818f2b652f695bc6601d9921666cacd2a73b61d640f5913d8c036485d9237691adad7032d60d3c4639418eb065a51a6aa32d68eb47514bd458f57610ed645dac19bca301e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m2808.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0xd458f57612c078b91a2e688bbac340acd510380d5301e4c11938604ed656274cc2173aa9ced6754a92d8d8b792368ccdb1336e90e41d39c08e7923ae9136464d99957495656d5c44575916c2d5b1116d4c5b57336a9cdc4b3761d444f515bd4d9360add8d936702d9c48e43539654ebacd4d30e71a571d35103d8217671a368ad361e5b1d33759 ++
      wordBlock 18 56 0x2f6576b632f69734a8dad2cb9923a648eb033b6953276cd5873a81d4c435549da448b5953a8cd321e558b968335a18168705a58f3288cd56752a82d6b4b902358d8d90338074e9023ac6d302e4c91932664f0b55274559d96b4ccc2b73481ced875481d640f5913d8c036749da40b691a39694e7a255d85594b57533514b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m2808.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x4b1d12d95530d61a2b86d322d959098242ce92aa64b6393688950025460962e258d89b9426e90a41d290d4a50029694a5ad31400ca3332c6d162e459d918404757127494a10128704b0752c2d520ad483352101494b8487a122e84a0222808abc62c1d90a0242a89286e4a3331441186088a20961e328ad161e4b0d62c35928aca5955258e12ce ++
      wordBlock 18 59 0xab4c51b461da22ad70c4c93152518d24664946f1876aa236488e90a4812ad24c4804640147aa5240a12448769222402ae5147618732894a825e48ab592ad84aba4312a0c636464411918470b529184b591467651bc94749536aa1cad8734a1dac8898222708a86e427092b264b4b32c0d164625220959525b38971a26d30a61e49b452910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m1350.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0xb340acd1a4987926d14a4412c744b6554c35728adcaa972d8e9488ab1d2ad95b3689162e458d918404757127494a10128704b075481b520ad988066e51a1ad6a201c840721c29440a54629c64a9102a460a9326a4f1a9402c440b14011d4c64119986068215a1956aaa690cea71d2c103b1182c5104587928604b0d59bac52181c8607268aa510 ++
      wordBlock 18 50 0x476899903476491daa51b2546f16ac6daa445244d99aa6a9d1c91b728ce9d1a51d6547616ae529ccab134519184b695474964079902e66649a0356a461ab59700cdc076706b5cb4ba407a94a8a744a9daca8076a035a81daa11bb00aec488b12a2c4c94711190666a2229066a7112c113⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m1350.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0xb12a2c4c988aa22a818b2162c8da419a9460b346814880a58e1a2b86d322d959098242ce92aa64b639368aac74ab65412f604e5013ac093c448f21252c495b8487a128084b5a22808aa262c1d8b0b6428090aa24a33a435a9440a54029518a9102a460a91c2a500a94622288a411ac103b1182c510928ae4cf2b33c812ce09654496384a2212ce ++
      wordBlock 18 51 0x22b94876aa2b5c8b592a08d04998188009214248d0a1c04480122a049031244c491b889029d1aa9076adadb13c419a208b3823948732a9ccaa8216a0d6a844c14a806460195b06648227008d9023a4112a045ad86d721cad8734a2236889822b5992b26901ea76b2a0f6a846eada5b00aec033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m1350.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0x728adcaa972d8eac35ab1d2ad95b368b161ec5b3b26d166101988066e51a1a56a1c1a88072101c87072221c9aaa435a9440a5462a4f1a9402a518b046ec440b1402cccac4a0312a8c4d732280c8c032689c9d874280d0aa1904666181988868215a1956aaa69046a433a9c74b1182c510c8a232310d058f471a66eb2ccf2c9d65c860a94431288 ++
      wordBlock 18 39 0x1ab94a732b4761640b999926ad65aba472d2e9d12a76b2a01dab696c02bb00cec4c9c407b102ec5b5b201dc80d72364d00af4033d1bcb4749641999a7468235a888a419a9460a7112c113c823726a9d044f4310d1c099b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m1350.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x936ab101ec5b5b201dc80d72270c8d93402bd1bcb47498b2162c8dc823726a9d044f43100522015950a4421a2b86eb242609368b161ec5c6812d604bd825a5096b448ca123c8494b8487a122e84a0222808aa262af18b0762cad90a0242a8928cf1300c8a03411bd0aa343008ab472085c8a232310d040f41638b0d64a2bc9d6425951258e1288 ++
      wordBlock 18 53 0x21da28ae521d92876aa2b5c8ae922d64d19da4a81c5c0812660510015180620018a80640019aa0923425000946028800a40044f11140048a81240e1266c499b162ec59db235cd1aa4194b0658c19a2114421c8d8732b108dc440f114bd1d8415ad0634819180664822700a46044a886d721d94889c22da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible1Modes.m1350.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x4591b208dc8aa326a9d044f4310d0c60948825b38971a45b3929104b1d12d95530d716cec9b44950025460962e258d89b9426e90a41d29400a5ad31400c7aa328cd1636461011d5c49d2527614a10128704b0752c2d52101494b5256f1280c4c032280c8c63414bd0aa0c510461832085c8a234103d058c951025878ca2b4b0d4a595521831288 ++
      wordBlock 18 31 0x11cca46349199251bc7106629234c480c48b8ab94316971046d1d8494a82ac6caba4312a1195b4b6954daac407b102ec42b71712c80d72270c8d93402bd1a2746f232c0ccb13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible1Modes.m1350.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x8f328bb592eeb0d4a935440e6f24e181391a576b166f259d663b59973ca5dac989d262882d8d8b7122de48b7aa368ccdb9439074e71239e48eba44d8b936664dd255749560cd595b571915d645b0b56c645b532322e8ea263ac99686e5a899b0766c8d390d5582b8c878e71a8eaa4b71a368acdbac4d87937595b0d56c74968ae5aa99b0d66cf2 ++
      wordBlock 18 50 0x2d694b6892db58eb035591969925b4496da58f21653a4969925b4c2d654d61e358b93c1d4f0d569638f07652ce9a8ae6a332d204b5002d6b4bb6135204d6363ac6ceb4c4e409567655b455d9459b2968405a56e3cad8f68a528094bda5d9439694e7a23ae5157615652d5d4c8cb5a3ad1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible1Modes.m1350.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span2808 : BetaIrreducible1Modes.m2808.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span1350 : BetaIrreducible1Modes.m1350.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible1Rows2
