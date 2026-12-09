module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible23Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible23Rows6

def input0 : Chunk := ⟨42,
      wordBlock 18 60 0x8704a22b690ada4b8ba427a9d2aa84cec50d04d98195b06648199308d90236609334495b12648499384a1a12f6870aa1cad87356223488bda2a1c8ab264a8992b264b4b932b64daaa42ba911ba744aa01da81cea076a846ea4c9ab192c033b13261d6cb06ce2a998aa862ae18b2962ce59282e906ea43bac06bb04aec133a8476c073a8376ad25 ++
      wordBlock 18 16 0x1214e1d928ad72c4890666c23760963443761163449531260c499a1266e12a684b1a12e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible23Modes.m1072.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨43,
      wordBlock 18 60 0x84b9a2a9ca7148136604e80195b08d9824c80a46045ad1256c499088bda2a1c8b2b62da592d2e4cad9334a94a8a734a9d12a83daa4c8b1102cd120624044481236a1206875b243b0a837aa1b5a9122c44d08b821a9c8705222a088ac22ca59282e905ea43ba912ea51a29c54a8176c4e8b1420199008e8042f0872b2c07308ec028d810ec2c448 ++
      wordBlock 18 2 0x1254e1226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible23Modes.m1072.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨44,
      wordBlock 18 60 0x84a9a12e692826a09d04d8013a006440195b0933429181133445ad84bda4270930b64cada52a2c440b1326c4cd04ed0189011122120690ec290dda7252a448b1134195008dc21a9c88ac22a998b0962ca58b39642b0a43ba9468a54a29c54a71b2a05dab396c133b1422c52806560236008e802958115224a8ba81d443b0872522ad9a8376c448 ++
      wordBlock 18 2 0x61421226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible23Modes.m1072.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨45,
      wordBlock 18 60 0x10cc2122684a9a12e692826a09d04e90199208e9024cd0a46042701152445a912568499284a1a1b5c876b22b618ae862cad92a264cad9334a4daaa42ba9500a744aa035a81daa11ea9102a4cdb133413b4095a4444887256a448053a21cec8aa662c258b2962ce5a417a906ea53a2c508b31a822f010bc242f0a447818d886b7290dea8376c448 ++
      wordBlock 18 4 0x876481468065482858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible23Modes.m1072.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨46,
      wordBlock 18 60 0x8704a4a9ba714814a80664819930952445ad1264e1280870aa2b598ad86428092d2e4cd2a510294a8a744a9d15a80d6a076a83daa4c8b00cecd12095a6a0dea86d6a448b06cc195008dc222a088ac222e08aa662aa18b09642b09282e4ceaa417a906ea43ba912eb04cec508b14a2cc6a06560295811320454890bc24a8ba847415680a362c448 ++
      wordBlock 18 4 0xa922212a084b9a1a9b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible23Modes.m1072.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨47,
      wordBlock 18 60 0x4d9813a4052a019100664823a4095202918116a4499284a021cd2888da2a1c8ae864a1b92b264b4ba446e94a8a7652a076a9326ac64b00cec076b1222c4c9b334813b406368232008ed212048ab724a4b935a843708705222a088ac22a998ab8642b09282e906ea73b2c06bb04aec133b1422ccea065602958115221cd492a2ec073055a22ad9 ++
      wordBlock 18 12 0xb026c12668764aa4888489a12a086a6e4a9ba73aaa05ea9306c0b3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible23Modes.m1072.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨48,
      wordBlock 18 60 0x8aa729ceaa74aaa09d04e80226008d90454912568499386d721c2a8734a2cad9286e4ac9932b69440a744aa11bb00cec075b1222cd1204ed01890063682569111221d6c8ab72a448b11342998116221a9c88ac22ae18b0962ca590ac24a0ba51a29c54a71b29ceca8176a135b04cec468066421cac873529cd408ec043b086b722ad9ab496c448 ++
      wordBlock 18 4 0x1244e1d92051a212a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible23Modes.m1072.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨49,
      wordBlock 18 60 0xa714aa09d04d80291888bda2b598b6964b4b932b64cd2a52a29500a734a9d12a83daa4c8a9402c075b344813b40624243b0a837aa1b5a9136c44d08b822a998b2964ceaa417a90eea44ba9468a71529c6cb04cec468b1422c528b33a815a806560199008bc023a00a56042f0113204548872b222f090bc24a8bab19428d810ec21c94a437ac448 ++
      wordBlock 18 2 0x84a8212e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible23Modes.m1072.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨50,
      wordBlock 18 60 0x6460199208e902548095242918116a612868734a1d94876b222368b2b6423690a024ac992d2e4cad9334a901ea40ba90aea446e9500a734a9d94a8076a4cda9402a501b02aec0f6b1222c4a8b133413b406368232008ed21206872562adc935a8437088ac22ae18b0962ca590ac290eeb04cec50806560295892a2ea0f5055a22ad9a437aa0dd ++
      wordBlock 18 12 0x8764845891254e122684a9a12e692826a09db02cc13a4052a01910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible23Modes.m1072.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨51,
      wordBlock 18 60 0x8704a9c520656819920664c236408e9024c81152445a9116b4499386d721dac8ad662b618ae862da59286e9440a54029d12a7456a035a81daa440a9322a505b00cec076b1402ccd204ed02569111222adc935aaa1b5a9122c1b3053a24a0ba41ba912ea53a2c133b11a2c4e8b142022f08735242f0930aaa11d0636028d886b722ad9ab496c448 ++
      wordBlock 18 6 0x8708814680654828581254a12e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible23Modes.m1072.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨52,
      wordBlock 18 60 0x92e2ea05ba86741366052a019920664c2548116b449921264e2a1b8a8722b598ad862da5908da428092d2e901ea52a29500a744a9d15a80d6ac64ab696c02bb00cec0abb12202320095a61206875b24a4ba86d6c1b308dc0437088a8222b08aa664a0ba417a906ea54a29c54b04cec5080656023600a5604548870b24a8ba8476c073055a04568 ++
      wordBlock 18 16 0x8a9701266089d02276109da12668764a1daaa922048930a262122684a821a9b8704a4a9b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible23Modes.m1072.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨53,
      wordBlock 18 60 0x656c226008bd02364109c045491256c49908734a2a1b8a8722cad8b696428092d2e4cad9334a9440a52a29caca734aa4c9b00aec440b1222c4c9b334813b40636825691112048da8481a2adc90ec29c94a86d6a44db11342998116221cec88a8222b08ab862ca590ac24a0ba51a2a05d056a01990872b21cd4a7352c07308ec043b086b72c448 ++
      wordBlock 18 11 0x21d9206142122684a821cea8aa72a09dab296ace404d9813a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible23Modes.m1072.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨54,
      wordBlock 18 60 0x51a212a684b9a2a9ca74aaad2d04e8024cd109c044cd116b4499384a1a12f6870aa2c2d92a264ac9932b69440a71929d12a7456a4cda9416c033b1222c4c904ed01890111221206a9122a44db06cec44d06660299888ac22a998ab862c258b2962ce590ac24a0ba43ba9468a7152a05da84d6c133b11a2cd2a0664023a0116a2a11d87252c448 ++
      wordBlock 18 1 0x21d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible23Modes.m1072.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨55,
      wordBlock 18 60 0x84b9a42c0a714aaca50656c2366093342918109c0495b84a1a1cad888d2223688bda2a1c8b2b6423692a264c2d932b64cd2a42ba9440a744aa4cdab192c02bb00cec4cdb34482320111221206875b2a448053a044e88aa662aa18b2962ce59282e905ea43ba9468a54a29c6cab396c468b1422ccea08bc042f08a86642f0a447aa0f506362c448 ++
      wordBlock 18 8 0x9120146806140285810cc049538489a12a6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible23Modes.m1072.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨98,
      wordBlock 18 56 0x66649aa6472a25cb4ba744a9d15a9336ac64ab696c4c9b1337111dc4d9316d6c5c4b211bc856f2364c98c726f1d00cf4689d1a3b4712645b9a1b3a4376c1b3c8377416e64179906e68675aa996aa85c06b72e2e906ea43bac12bb04cf109ec827720b5d05cd90aea8476c073c8475a1b5706cdca4ba8376ad25c45bb1696⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible23Modes.m1072.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨99,
      wordBlock 18 54 0xa942312a072641cb4ba9322ada5b00cf1366c5b5b22f0c8d934300706d5c890a9122c44dc4c81906e661419898666619a9c68175a19d6a261a998701ae905ea43ba912ea51a2c4e8b1422c528b33ab112ec827722a0c8cc34173d0ac34330d1cc9c073b1323115ec5c599890686d5ca4bb1123116ec8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible23Modes.m1072.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨101,
      wordBlock 18 60 0xa942346b1d1adb477166649a0766ae91c842a744a9d94a8076a11ea9336a500b03dac4cdb344acdaac40bb1364c5b5b211ed09c34689d1a3b46f2d1d26a448c4c831326c8375906e66141985866e71a09d682d5a8586aa85ab99a417a906ea44ba94e8ab396c468b13a3109ec44bb20b5c8cc34330d1c2b4732b1323474aa437aa0ddc5a5b2320 ++
      wordBlock 18 3 0x1cb4972141cb89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible23Modes.m1072.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨105,
      wordBlock 18 52 0xa942312a0d1c25c99072d2ea4c8ab6971360c5b5b4689705adc893a9122c44dc4c832326641b99850666619b9c68175a19d6a261aaa1702ce905ea43ba912ea51a2a05db04cec468b13a2c508b33ab112ec827722a0c8dc32771d02cf412bd05cf433066641c0abab1959890686d690deb11232320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible23Modes.m1072.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨106,
      wordBlock 18 56 0xb1025cb89a94234709640b9995866649a0356a561aba472d2e902ea54029cd2a8076a4cdb1326c4cdc4a1b1360c5b5b415bd0c034689d1a39c16b7224310dec45af1320c83759b9c682d5a8986aa85ab99a54a2ace5b04cf22a0c8ac32330c9ac72731d02cf4133d0dc1c0aba73532360d1d299890a437aa0ddc5a5b2320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible23Modes.m1072.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨108,
      wordBlock 18 58 0xab09712a066649aa647264e902ea54029d12a8076ac64ab696cdaac40bb10abc4d9b201dc9a272749d00cf4280d1a274712d1d25916e686cdc890b06cf132064179906e66261a19d6a261aa996aa85c06ba417a9528a7152c06bb04cec508b14a31756c8ac32330c8dc3412bd05cf470aa8476c073c8477236066241a1b57292ead25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible23Modes.m1072.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨112,
      wordBlock 18 60 0x84a9a4b8b04bd8195b06648199308bd823640932424cd096b4295b10bd844c91133445ad126484993848da1c2a888d222368b2b62da5908da4a1b92a264b4b932b710adc44771286c5c4b201dc846f2364c8d9b2631d056f4689d1d3a1206872564a4bc437b20dd870522a218aa662ae18b0962ce59282f209dc82d74133d05cf10aec8477116e ++
      wordBlock 18 8 0x8a8332264d1a4412e609314258d1254c4983⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible23Modes.m1072.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨113,
      wordBlock 18 58 0x8ae7028581142049538aa73106e04d9814a80644022f61234048d2126421cd28a8722c658b2b62da592d2e4cadc4d9b215ec8983402bd02b413b40624044481236a120690ec24a4bc437b1326c8c98199808b8029988705222b08b29642b09282f1756c827720b5c8cc34173d0ac34330056a018d00664045a80a3621c94c45bb2320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible23Modes.m1072.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨114,
      wordBlock 18 60 0xc585813a40644024cd0a460427010bd844c91133445ad126421dac888da428092b264c2dc40bb111bc456f1300c4d8316d6c80774270d0c034689d1a3b474904ed02320095a444488481a43b0c45af1320c837419500666029981162222b08aa662ae18b297209dc8ac326b1d02cf4133d05cc199008e802958872b24a8bc42b81568c8c83416b ++
      wordBlock 18 3 0x22b9c8489a2a9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible23Modes.m1072.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨115,
      wordBlock 18 60 0xd1ac413a406440199208bd823a411334454912348495a86d721cd2876521dac888da22608b0b62cad908da427092a264ac9930b64cadc4a1b201dc89832300c8d934672d1a2746f2d1c4b474904ed0232008ed025691112212068ab731320d192814e8113a21cec8aa862c258b397112ec82774330d1c2842f01132242f0c42bb17160a3632320 ++
      wordBlock 18 6 0x51a0285810cc2122684a9b106e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible23Modes.m1072.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨116,
      wordBlock 18 59 0x24b8bd1c2414a80664819930952448d21264e12808686e1c2a8734a2260889c22da5909c24daac456f1300c4d8316d6c8077415bd1d24189008c8025691236b10dec45af1320c8c9b464a0654222b08aa662aa18b09642b09282e4ceac44bb22a0c8ac32731d02cf412bd0cc343700634019580a56044c888bc24a8bc847415680a3632320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible23Modes.m1072.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨117,
      wordBlock 18 60 0x52a018d20644019180664823a40952025a90a46044c91234a1cd28765222368a8722ba1908da4ac9936ab101ec40bb111bc4c031364c4d9b2366d0a034689d1d2413b40636823208481a2adc9292f1320d05b8195010dc222a088ac22a998aa862ae190ac31756c8ac32370c9cc740b3d04cc2958873524a8bc8d8340abd1d2815688ab672320 ++
      wordBlock 18 5 0x2427610cc21226c41bb4709⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible23Modes.m1072.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨118,
      wordBlock 18 60 0x4e8014a806348226008bd024c9109c044881132445491264e12808686e1c2a876521dac8a86e2c6592b264cad936ab111dc4a131364c5c4b201dc80d72270c8d932749d00af4280d1b2b46f2d1d241890095a44448875b22adc90ec0299888a822c2590ac24a0bc827720b5c84d722a0c9dc7412bd04cf470ad1dc815a80664043b0872522ad9 ++
      wordBlock 18 9 0x4913c4980146808b90258d84a821cea8aa724b8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible23Modes.m1072.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨119,
      wordBlock 18 60 0x1234a1cd2876521dac8b6964280c456f1284c4d832260c8c032689c9d274270d0c03468904ed01890095a444481236a43b0c437b116bc4c9b2326d1928195008b821a9c88ac22a998b29642b0c82772330c9ac72771d02cf412bd05cf4330d1c2b4732056a018d00664023a00a56044c890bc24a8bc5c5b2360055a028d810ec21c94c8c83416b ++
      wordBlock 18 6 0x8ae721cea8aa73106ed1c2414a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible23Modes.m1072.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨120,
      wordBlock 18 60 0xc5d4b47090634819100664823a40933425480a46044c91133445a91234a1cd2876521dac888da2cad930b64cad936ab102ec456f1286c4c031360c5b5b201dd0c03468ed1d2413b40636823208481a1c958ab73116bc4c804370873b22c258b2962ce5c427b209dc8ac32330d02cf4133d0dc019580a5624a8bc42bb2360d1d28156886b722ad9 ++
      wordBlock 18 4 0x10cc045898489a4a09⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible23Modes.m1072.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨121,
      wordBlock 18 60 0xc41bb1656c5d48191006568199208bd823a40932425491152445a9116b448d01234849921264e1a1b86d721c2a870b61cd2876521dac8898222708a86e2b618b696427092b264daac4c1b1364c89832364d00af4270d1b2b474904ed02320095a44448875b22adcc4c8014e8873b24a0bc44bb2135d0cc022f090bc24c2ac847418d80a3632320 ++
      wordBlock 18 9 0x21d928ad721d6a054a028581142212e692e2e4c12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible23Modes.m1072.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1072 : BetaIrreducible23Modes.m1072.Ranked models[3]! BetaPrefixes.p331 20 50 :=
  (((((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible23Rows6
