module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows34

def input0 : Chunk := ⟨26,
      wordBlock 18 60 0x4b0752c2d4b1812c64518a94631519c14833521014c2b530b5901e646ad98a86664d9b9468695a8706a201aa196a981aa646aa25aba0700cdc075702b9c870722a1c9907264dc9a872a26902ea446e9440a52a295a8a71929d12a8076a0f6a846ea465a9326a4cda9416a51dab476ada5b00cec0f6b11c2c4c9498c52c65518c99990681d5c1ab ++
      wordBlock 18 44 0x45ea947905364dcb13a8192cc88b3641171245e491d9047649281e4b06546c951e494903646a99a7466e81aa8c7064dca7072c6dcb93a52ba9c60a76429daaa9222ada4b03c6c113b12a6c505b16b5162e45b59181b460791840470a91c2d476b12870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1084.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨27,
      wordBlock 18 60 0x4a461295b4b0b52c604b5914631519c146ca520ad48335210948725252d4c2b530b59076645799840668719a6468075a035681cda0766a1c1aa196a981aa636a991c02b700cdc072702b5c843721cdca7372a25cb4ba435a90f6a51029500a71929cd0a734a9cd5a8076a073a847aa470a9322a4c9a9336a518ab192c4cdb34491c2c642bac073 ++
      wordBlock 18 55 0x1471066989aa44b33451712463491912471811c6249d9946c9523414910530a54c425352d9066641cd9912669819a6666d79a15e6a999aa706ad71c14b724429066a50b69c60a718aa485a9236ac63ab2b6c489b12b6ccadb3442cd1a458b916d645c59181e463411910465791d5c498d52636499c126764a065281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1084.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨42,
      wordBlock 18 60 0x932424cd093d425a5096b4295b10bd844c91133445ab116b4495b126484993126a849ab84872122c848da12d68686e1b5c870aa1c2d873562234888da22f58a8722a898abc62cad8b6964232908ce4a1b92a264b4b930b690aea435a911ba71929d12a8076a073a9336a4f5a9416ac64ab696c02bb01dac0f6b06aec4c9b13361a1ca8476c073 ++
      wordBlock 18 60 0x4e8815660a334439392e4e4cd19352e902aa740aa064052b8191a0a3c428f5109cc43ab1153a126686b5a1d928aa062b5c8ad922ba38b0722ccd8b59242ae928c64ace92bc69066a446a91aba50ba94aea76aaa0cda9206a48db00cac0adb03c6c113b110ec489b12a6c4ceb340acdab04b5812f604d98195b0657819920664c22f608d902366 ++
      wordBlock 18 2 0x86e8ac0d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1084.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨43,
      wordBlock 18 60 0xa56c42701152c45ad1232048ca1234048f0123c8494b1256c4990848b2122e84a02128484b4212d684bda1a1b8687a1b5c870721ca8872b61cd08734a1d94888da23a08a86e2a1c908ce42f2928ce4a8892b2a4b4b930ae901ea41da9116a71929cd2a83daa11ea9322a518b13c2ccca056a0199008bc023a010bc21cac90bc2a075ab196c073 ++
      wordBlock 18 42 0xa9338295e109cc484086b5a1b648a9922b5c8ad922ba48b236424092bca4cd0a419a91aca718aa01ea9236ac63b10aecd02b3440136604e5013a004e9013ac0634818d606460195e08bd8236608e9424c8093c025a00969425ad0a3c02918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1084.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨44,
      wordBlock 18 60 0x10bd843a81133445491152c49481252c4990126a2121e848ba128484a1a12d684bda1a1e872a21cd587652227088a0222f688e822a898ab262b598b076423690a024a8892a26902ea42ba90d6a446e9440a54629c64a72b2a01da8196a0f1a83daa119a91c2a4c9a9336ac64ab696c075b02aec470056a01958066402360115221cac92a2ea0f5 ++
      wordBlock 18 48 0xb03461a6086d821ba090e42ccd1052b843901244e13a086b5a2a8c8ae922ccd90a0e4a3192bc64c8b933569460a52ba9c60a9236c08bb03c6c429b10b6c503b3336cd10b344c12d604d80139004e8019180656c227008e9024cd0952025610968025a5096b429180a56c4270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1084.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨45,
      wordBlock 18 60 0x95842918109c044cd113c04549116a448c81234048f012528495a1264a128684aba12d084b5212f68687a1ad4873421cd2873561d94876b222368898222f48ab262b598ae862c1d8b2b642f692a264ac992b2a4c2d936aa901ea42ba9116a51029cd0a734a9cd5a83c6a11ea9102a460a91c2a518b01dac0f5b11c2c4c90634042f090bc2a0f5 ++
      wordBlock 18 53 0x24d91b034413a2b02a6c1a9b334412600499814ae08c60484086b5a1d5c8ab322b5c8ae922c858b2362d618b5924a3192bca4ca9933229066a42b69c60a718a9daaa8066a0ada8336a42da9236accdab462ada1b03c6c42db12b6cd1004b58139404eb018d6066482260089c022f608e9024c80933424f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1084.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨46,
      wordBlock 18 60 0x116ac45ad1234048f212520494b1256c49921264c49ab84a0212a884b4212d68686e1c2a8734a22608aa262c1d8b696423390bda4a3392a264aca9332a9076a435a9116a446e911da52a29cd0a734a9d15a8076a035a81daa0f6a847aa460a9322a500a9406a505a9476ada5b00aec033b03cac4f00634022f008d80295810bc242f092a2ea11d ++
      wordBlock 18 46 0x4e8acd110499819950a202126686b5a2a888b582902ba419a942da511a951ea718aa41db022ec113b1226c48bb133accd0b344c12d604d8014a8056b419180656c19920664c227008e9424f00952025490958025610969425ad0a460295b109c042f2113c04549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1084.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨47,
      wordBlock 18 60 0x8e9024f10952025490968429180a56c42f2112a045491232848f212528495a1256c4992848da12808686e1a1e872a21cd287652223688a022a1b8a8722ac98ae864233908da42a89286e4a8892a264ac992b2a4c2ba407a902ea41da911ba54629c64a734a9d10a76b2a119a93c6a518ab192c0abb1222c4c908d802958115221cd492a2ec073 ++
      wordBlock 18 58 0x61ce1ba2a8332c0d104e8a12d286d9a4cd1a5198127608c604273121cc49138491a12668764a23a48aa222acc8ad722b648ae922c1c8b5924af192bca4c8ba40ae9066a42ae9446a744e9daaa807aa488ab686ada4b00bac0f1b10aec443b122ecca8b32aecd1004d80136604e5013ac052a01558056b0191006460199208d902366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1084.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 18 26 :=
  ((((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible25Rows34
