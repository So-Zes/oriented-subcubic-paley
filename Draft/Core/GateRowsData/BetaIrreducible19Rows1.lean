module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible19Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible19Rows1

def input0 : Chunk := ⟨52,
      wordBlock 18 60 0xb210c451004c60251d11eaa408ba7112a1a5ab416c87304d981910096b429180b6944993136aa1280852a21b5c88a022b598ad862da590a024488a407a94a8a7192a01da80d6a505b00aec0abb1222cd1205440175e06580275912eae161e88a229046ab0d6cc32095642561126ae12a808d804548868721c2c92a2ea11db01ce1a2c90a224aab ++
      wordBlock 18 6 0xac06116612e4ec82b064002b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible19Modes.m3214.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 48 0x9bc61b5c88a022b5990a024b4bb1222c6f2b3348175e06eb0459088a229046a5642a045aa182c04304b50135e04eb019a8093c425590969448ca123ca121e84ab212d486b521c1c8abc64a339332aa065a9196ccca08e8045a8a7352c0730564029a0868b24288928aeac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible19Modes.m3214.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 57 0x220cdb210210860abc448a886a129c44b21c044881264e10ae85b5a228089bc62ac98b6964280a407a90aea7192a01db00aec033b1222c4a8b30aacd12066801bac10a20459012eae2619a5642a105b040ecc3204b5813ac093d425a58487a12ae84b5a2af1a8196a465a91d423a0872b2a075ab19415900a6821aac90a22ac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible19Modes.m3214.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0xab2449020a3202af1843582270093342918123484b4b842ba128686d7220f58ab262cad900ce4cd2a42ba98d0a7192a260aa462c02bb1402ccd205d7822c80a18044d08587a22c8898662aa9a411a971eaa182c04304d7844f0123c8494b84aba12d68a8c62c1d9332aa460a91c2a518b332818d08a86642f0a83d6c0730534042c8928aeacf5 ++
      wordBlock 18 2 0x9052c1900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible19Modes.m3214.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0x7290e92d6a8696a5a5ab33710d6c48bb12d6c5a1b1766d044f494b669919b5c6aa25ada57210dc993736aa96d6a7192a4cda9416a6f1b00aecd12c4a1b1366c5b5b1b5cc80d72631c9a274712d2d2d9046668b1a085a411ac103c421b2085c9865a1a5721cdc9ab729ce90d6a93d6a51dab47712aec4d7b414b642b9c1aba83d710ae72eaeacf5 ++
      wordBlock 18 17 0x1a435a487b482b69215a48d7244e9246a499aa48dc499b4903d244dcc32a98671a2c7052dc94b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible19Modes.m3214.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 56 0xa8695ada5a5c5aa4c8a9402c2f0b1b2ac6f2c5b5b1b5cc8bc34033d0bc34300d1b2b46f2d1c4b4b4b64119a0856b1d5c043728adcc72a441a971eaa182c2c8b13431aacc82172288666a19b94721cdc888722a1c9a8729cea518c4ab31316c4d7b2318d052f42a8681d5c073a447aa075ab197115e66eb1a9a0a5343171e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible19Modes.m3214.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 57 0x32aa968235c94aa96859d94676b1a2706a101a9186aa25ab5972649cdaaa5c5aa6f1aa462c2f0b1b2ac6f2c807720f5c89832b59cad874270d0bc3430064119908666181a085731ca9106a5c7aa860b0b22c4d0c421b42c86a1c1c9aaa445aa460a91c2a518c4abb1316c5abb2761642baa0f5c42bb111ed1d299bac6a18294d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible19Modes.m3214.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 56 0x686b5a9586b695c8427264295a8a9322a501b0bc2c6cab1bcb2958d056f42f0d1c4b4b4b64119959066681a0856b1d5cc72a441a971ea9c66c103b0b22c4d0c6ab32085d2aad9b9468695c08b721c9c88b726a29116a8196a465a9466c470c445b12acc4c5b1358d022dca8ba447b2360d02ada86072aaeac75c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible19Modes.m3214.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨106,
      wordBlock 18 60 0x67571c15b7364999607052dc94ba96859d94676b1a9586ad65c992a407a902ea54029918a76b2a4cdaa462c11bb12a2c6cac64632b61d12a1908668215a96070a22a719b040ec510c421b1510c8d234083d040f4aab662a19b947022dc88b722ae90d6b332b12aec4c43135cc5abb2318c9d8590ae702adca8ba7352a0f5c42b99baca54434288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible19Modes.m3214.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨108,
      wordBlock 18 60 0xa8696c113c459999586a201a9586ad85ada5712a1c993736aa9500a64629c64a8076a035a9416c1abb1402cd12b36ab1366c52a31b5cc8a032b59cad874548d18cb4b4b641199a2c6a581c043a411a9c74a8416a719ab0d6c103b30cb1510c84172960d020f4aab662a1a1a57022dc873726adca73c4aa31318c8c63408bc457a9510c5d7b4348 ++
      wordBlock 18 4 0xb1eaac7127052e9066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible19Modes.m3214.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨112,
      wordBlock 18 60 0x121ce241d8aa07122ec9a07462ad1c0b494b04d9816d6093342da512d2c4daa8407a10ae84a1a16d686d72201d880d62a898b2b62da5900ce4b4bc4a1b1366c5b5b2631c9a274033d1c4b4b4b05d782cf512eae161ec421b2085c986412d6093d425a51252c49ab8487a12ae8a8c712aec4d7b16aed052e1a1cc42ba1a2c8b0d64a2b930cb175e ++
      wordBlock 18 13 0x3482b094142ac91364a26c9c92374903d244f491bd28ac251d0abc447aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible19Modes.m3214.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨113,
      wordBlock 18 54 0x86e53122ec58bb4702d252c24c888a0223a0900ae403390a031910c8c032918d0c0346f2d1c4b4b4b08b2044d0116404cf285342228888b222c75c54431aacc821412d604d781394123ca121e928cf1116c4ab3135ec8c63414bd0aa015a808bc023a0113221cacc5c5814d00a68042c8868b24288928af175e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible19Modes.m3214.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨114,
      wordBlock 18 56 0x8c601d94076b2128688076203588a024280c64431958c98c72958d056f43000658027590b3d445908587a2619c421b1510c587b1aacc82172960d040f4aab04e5013ac093d425a510ea049a88487a122e84b5a2c1dc4abb1310c4c6316aec9d87408b08d8023a0115221cac92a2c29a010d221aac8b0d6428892aaf4348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible19Modes.m3214.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨115,
      wordBlock 18 60 0x86e522a81c48bb494a136aa101e842ba12868807620358aa262ba1936ab1910c89832300c98c72689c9d272918cad874270d0c034672d1c4822c809d642cf5133ca14d08587a1bacc421b1510c8214135c04e5013ac0956425610968428f0113c048ca123c849aa8487a122e86b522af1c445b1316113222a1990bc3111e0534242c8933cb171e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible19Modes.m3214.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨116,
      wordBlock 18 50 0x136aa1280880d622808aa264033902ae4280c64432b61d0c0346f2d1c48196008b204bab133ca14d088a231510c8417296008d6025590969444f0123c849ab84b5a2c1d928cf12a8c4c5b131ed022f414b0634022f0115224a8bc8d8014d010b222c3590a224a2b930cb171ec9d674348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible19Modes.m3214.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨117,
      wordBlock 18 56 0x11440151808c6012f4136aa22808ae864033902ae428091bca4daac64432958d01cf4300054401bac133ca2288c54432960d040f4aab04e5013ac093c425590958425a11232848f2126aa121e848ba12a884b521ad4870722af1928ce4ccac4c431318c9d87408b115221cd4c8d83474a0a5821a2c90a23175ec9c674348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible19Modes.m3214.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨118,
      wordBlock 18 57 0x3482bd20cf462ad1c0b494a04bd01dac136aa128488a022ba1900ae403390a02448891bcb1364c9d27402bd00cf4270d1bcb471209d64459012eac4cf288a232105c8a2012d404d7013ac093c425610969448ca123ca12ac84b521ad48abc62c1d928ce4ccac4d732761056a0199008e8045a8d1d2829a086ab24288c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible19Modes.m3214.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨119,
      wordBlock 18 54 0x86e92139486e522a819022e128488a0223a08aa2640ab90a031910cad874300d1c4822c8116404cf288a2222c88b1d71510c82172960d2aac139408d6025590969444f01232848f21252f1116c4c5b2318d022c15a80634022f008e8044c8116a242f0c8d8029a010b20434886ab2428892aaf171ec9d674348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible19Modes.m3214.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨120,
      wordBlock 18 56 0x11440151808c6024cd136aa128688076203588a0240ab91bcb1910c98c72958d0c001510065801bac133ca1bac898671086c5443161ec82172960d040f4aab04e5013ac055602358093d425590968448ca123c849aa8487a122e84b5a2c1d9332b12aec4c431318c5abb2761065604548873524a8b0a582428892aaf4348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible19Modes.m3214.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨121,
      wordBlock 18 59 0x221a592e4f10f6ca402139484eb21b94918ab494a136aa201d880d62ba1900ce4632c4d931910c8c032918cad672b61d0c034632d19cb46f2d1c481bac08b20286012eac4cf286eb222c8c54432105d040c135c04e5013ac0956425610969428f0113c212d686b522c1d9332b131e08bc044c888bc3111ec5c5b474a053422c3590b23171e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible19Modes.m3214.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨122,
      wordBlock 18 59 0x2505114004d9287590131004c60151808c60251d890771166c62a02da5136aa1280880d622808aa264033902ae4280918cb1910c65632749cad874280d18cb471205440196009d644bab88a231510c84172288ca583410304d7825590958425a5126ae122e870724a33c4aa31310c4c602360115224a8b868b22c3590a224aabc5d7b4348⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible19Modes.m3214.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨123,
      wordBlock 18 59 0x3482bd20cf122ec58bb494b04bd01dac136aa22808ae86402b900ce4280912231366d00af4033d09c34280d12202759116404cf288a222c75c6ab32085c8a2012d404d78139404eb024f10958425a51232848f21252c49aa8487a12ac84b521ad4870722af19332b135ed0aa015a80664023a0116a21a1cd1d2829a0868b24288c5d7b2759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible19Modes.m3214.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨124,
      wordBlock 18 60 0xc48bb18a8d18ab4702d22a012f6076b02da51122044a81264c4daa8407a228088e8226318ab262da5900ce428091223101ec4a1b16d6c89832631c9a2726f1d0a0344a806eb02cf511642161e88a222619c421b161ec84172288c986412d604eb024f509696121e848ba12d68a8c62af1928cc199008e8045a8872b310ae0a6821aac928af4288 ++
      wordBlock 18 6 0xd20af4903d244f491b87213121e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible19Modes.m3214.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨125,
      wordBlock 18 60 0x8aa07122ed1c0b494b0898024cd109c2101e842ba1286880762035898c62a89900ce44c8c64432260c8c032631ca463402bd01cf4300d1bcb4712d2d2c175e08b2028600b3d444d0133ca161e88b222aa9c421b1510c8217261904b58135e113c048f28487a12ae870722a318b0771316c5abb414b063421a1c88bc014d010b221a2c928af171e ++
      wordBlock 18 2 0x114002318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible19Modes.m3214.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨140,
      wordBlock 18 60 0xc92b72505d240f49132b3d4aaf132e4d176651ea949abc48bb12d6c5a1b251dc9a0496d6300ccc1ab31e48cb4b336a91a1c471912da5500ad4b4bc4a1b20f5c9a274073d1c4b4b4b2b0d4cc32c421b2105d040ca41d290d4a51d29694ca33518a9482b520cd48735252f12ae298c4aa19470b14c2ac42b8961e29864cbab45d7926194b0d7175e ++
      wordBlock 18 5 0x3166644919127644d994792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible19Modes.m3214.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨141,
      wordBlock 18 54 0x276b0a5002b6951990475912260489c128404a461427052d2f102ec52a31910c8c03402bd01cf4300d122344a8d19cb46cad1bcb47122a680c590461811a2c528af2085c8a20962e29460ca33458b9482b520cd48735252f131ed052c971626870c5a8470b14672c5c589510258789a2c328ad175e4b1d7171e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible19Modes.m3214.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨142,
      wordBlock 18 50 0x5244f1686276b0ada532a2d1910466411dac49d25427052d2f102ec80772035c81d744a8d2d2ca9a02a8a4c590465814348c54431aacc82174103d2aac962e26e50a43549d8548705252f1310c4d6316aec9d87414b2ac64c5a8498c710ae25440961e26eb0a6194587927594a1832719⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible19Modes.m3214.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨143,
      wordBlock 18 57 0x14792d1403208dd1c08c792336a91b5c475912260489c12749521094daac80772035c8c032689cad874300d19cb46f2d1c48ac35314411860c421b1106c544342c826e50a43529460a5a129e84c7aa49d8528704b0754872525294d4ac4abb1316c5ab897162a864aba1519c9474ac42bb111e258789bac2986527594a183171e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible19Modes.m3214.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨144,
      wordBlock 18 55 0xaa8129a24aa89526acada5300ccc1ab31e48ca8b336a916d649d252840c52a32749d056f47122b0d4c510330c91860465814348528af1106c84172960d020f4aab25460a41d290d4a5a5328cd2761518a948725252f1116c4aa31316c4d632761d022c97162ac64c632519cb171625c78ca2b49d652c35c5c7b2719⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible19Modes.m3214.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨145,
      wordBlock 18 60 0x3364b1046c9c049d94276b0c6ca31bc8c792336a9167647351236051b294843c52a32280c9a2726f1c9d274033d01cf411bd122344a8d1bcb4a8b31441196050d214a2b533cb1510ca5834103d2aac962e26e50a51929684a7a1328cd162e520cd4d4ac4aa32358c9d849a1c2ae851c2c4a561474ad02ac9510258789a2c45d7927594a583175e ++
      wordBlock 18 1 0x31666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible19Modes.m3214.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3214 : BetaIrreducible19Modes.m3214.Ranked models[3]! BetaPrefixes.p331 30 60 :=
  (((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible19Rows1
