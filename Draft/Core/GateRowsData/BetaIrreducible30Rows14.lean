module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible30Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible30Rows14

def input0 : Chunk := ⟨20,
      wordBlock 18 60 0x51b29474966141989866649a8586ae65aba3701d5c1ad72e2e911ba52a29c54a744aa11bab192ada5b00cec468b1222c4c9b16a118d446551985466171ab1d6ae75ca8da46a2c1a8b10aac50ab14a92635499c1281d4b1812d61519c14c2b642b1aba072a22a0f1ab1812c65518c9474a530a99990681d5aba1a7351195c518cd91a8681c1aa65 ++
      wordBlock 18 3 0x2ccadab681195a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible30Modes.m826.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 56 0x4764146c8499d9a9986aa85ab19701d9c1ad72a25cb4ba43ba9caca744a9d94a847aac64ab696c12bb12a2c5a846151185c471b91d164b199477364561985466171989ca71baac66b142ac52a4a5652c604b5812d616a9829d10a84651958519c99990702adca8ba447aa075b1321474b66651aba5706a29118a735aa0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible30Modes.m826.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 59 0x2c50b46461195a476b1263649bc54636530b54daa640b9909e66441991866649aa196ae65aba4a407a94a8a734a9daca8076a11bb03dac133b12a2c4c9b1336c508b14a118d446551477364561a09868561aa1d6aa769caea73baa130b04c1181e498d5281d4b58191ac706a926316ae85c0ab72a2d195c470b9474b642a19994a735aa118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible30Modes.m826.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨23,
      wordBlock 18 51 0x199164b695a8586a461ab996ae91c07672e2e9ceca744a9daca847ac133b1326c508b14a118d4465511d166a875ab9d701a29068a71baac66b11aac50ab14a92635499c1281d4b5854c2b6a9829d10b01c9463251d294c2a6ae86a11d46571463366651aba5701c29118a735a9d16a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible30Modes.m826.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 52 0xb14a6c42b4a06d99926664da19d6a991aaa16ac65c1ad72a25cb8ba446e94a8a71b29d12a80d6a076ab696c076b14211c6e475592c6666151a09868561aa1d6ac769c56a71baa130b04c2c50ab16a9195e4a07529594b581c1aa72a211958470b14632702ad181c470b94633519cdaba5a4462a118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible30Modes.m826.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨25,
      wordBlock 18 53 0x1985866261a0b56a161ab99700ce902ea417a9cacab696c06bb11a2c488b1326c5a8463511c6e475592c664b599a0986aa75ca8da46a29c56a71baac66b06a1181e465792c604b58546706a982a0f1470b12c6551d299990681d5aba1701ce9cd4470b94633519cd474b642a191a866651aba5701c2c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible30Modes.m826.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨26,
      wordBlock 18 56 0x51ccd2da5536a9aa196ae8daba4701d5c1ad72a25cb8ba446e9c54a744a9d94a76b2a11bb04cec468b1222c4c9b1336c5a846151985466171989c6ac75ab9d72a3691a8a72ba9ceeb142ac52ab16a9181e499c128194a0752c60519c14c2b6a981aba072a22a0f1498c54632642b99990a83d6ac65470b946336ae95c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible30Modes.m826.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨27,
      wordBlock 18 56 0x7282ec4a9464614c6a64579a0766a461aa196a991aaa1700cdc06b72d2e9d12a81daa11eab192c06bb1326c508461511d564b1992d666607198546a875aa9d701a1ca8da72bac46ab142ac52a460792635499c128194a0752c606a9829cd0470b12631519c990aea447ac4c846071195c470b94633681c1c070a745aa0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible30Modes.m826.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨42,
      wordBlock 18 60 0x656c19920664c22f608d98295b1132444cd116b61a1b86d721cd5888d222f690bda4a8992d2e4cad936aa905ea41ba90eea446e9c54a73569d12a81daa0f6a84d6ac64ab396c06bb03d6c12b08b84458a88b862a9d8aa964a8da73baac6606358195e08bd423a51152e1a1e888d64232908ce1a1c870b2a0f5b01cc22f1116aa1cae8735a9cd6 ++
      wordBlock 18 9 0x2264a41aec489b36b62d660a67444ceb142ecdab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible30Modes.m826.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨43,
      wordBlock 18 51 0x22f60a56c2998109c045ad872b622e088bda2a1b909c24b4ba847aada5b01ae2a9d8aa964a8da41a29ceeab19ac50a056b0195e10bc8454b8687a423390bca4a8892b2a4ca8056a018d00664022f008e8044c8116a21a1c872b2911ea81d6c0730657019941132a1cd6a735a9d16a81c2a0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible30Modes.m826.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨44,
      wordBlock 18 50 0xa66042f6112a045ad8735623a0909c242b092d2e9c54ab192c075b02aec12bb11a2c4a8b133422e18aa762ae58ae964a8d92b3415ac0635829598687a22f5932aea0f1a8466ac60056a01958066402360115221cac8a8664a8ba83d6ac650665022f108d861c2e872ba9118a735aa070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible30Modes.m826.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨45,
      wordBlock 18 53 0x2858112341992109c045a9872b62236889c222f68b2964a89936aaa076a83dac468b36aa2a9d8aa962ae592a364acda41a29ceeab19815ac90bca4ac892b2aa0f1ab182c0720634022f01132222f08a866911ea7352a0f506570199408d8423a111328454a116aa1c2e872ba1cd68a8769d16a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible30Modes.m826.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨46,
      wordBlock 18 52 0x56ac14e8056b4195b0664c22e00a462227088ac222e08ad864b4ba417a94e8a84d6ada5b00aec133b31aacdaa873ba22a188ac62ba5ab19ac46a08e9429591152c45ab872a22235908ca423390bca4a88930ae4cab06340195808bc0236011322911eb132044ca116aa1cd68a8769118a745aa070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible30Modes.m826.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨47,
      wordBlock 18 60 0x6540195b0a4604370116a61a1b86d721cec888d222a088bd24ac992d2e4daaa40ba905ea41ba911ba52a2a076b01aec0abb04cec4a8b1326c508b14a2cceab36aa23a1a71baa130ab19ac0a80657842f28687a1ca8908ce4a8892b2a4c2b932ac195808d802958868721c2c873524a8ba7352c07306350199408d84454a116aa22f1a4462c4ca ++
      wordBlock 18 6 0x654e2b58909ce946ca53b014a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible30Modes.m826.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨48,
      wordBlock 18 55 0x2cd2d08e8e9c500656829981132445a9116b61cad88ac222f488e82427092b264cada734aa035a846ea135ab192c075b04aec133b11a2c4a8b33aa23a18aa762aa58ae964a8da42a2c42a056b042f2116ae423392a224aca930ae4ca8056a0199008e821cd4a8476ac6506350199408bc423611132a22f1a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible30Modes.m826.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨49,
      wordBlock 18 50 0x53a022f60a6621cad88bda2a99909c24a89a417aac64b02aec12b88a862a9d8ae964a8da41a29ceeab19ac50a056b018d608e9442f21152e42f292b224aca932ac15a80634019580664023a01132045a888bc24a8ba447aa0750665023618735a9cd6a745aa070a83c2a118b01c2c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible30Modes.m826.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨50,
      wordBlock 18 59 0x22a980664845a9872b61dac88a8222b088bd2423692d2e4daaa407a9ceca76b2a01da83daace5b02aec12bb12a2c4c9b1422c528b36aa23a18aa762ae592a364acda42a29cee08bd429591152e1a1e90bca4a8892b2a4ca8932ae9d10a8464195808d802958873522a19a83d4195c06650236108e8445aa872ba22318a8769cd6a8462c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible30Modes.m826.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨51,
      wordBlock 18 57 0x44680a6762ce092d2814e8056b419920664c2270109c045a9116b61b5c889c222f68a86e2b5992b26905ea54a2a11bb04cec1abb11a2cdaa873ba23a18ae969068a73baac66b11a815ac116ae4232908ce42f292b2a4c2ba83c6ac60b03c822f01132222f0a447a9cd406350195c08d8423a11132a1cd68a8769118a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible30Modes.m826.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨52,
      wordBlock 18 60 0x664c23660a46045ad8686e1b5c888d222a088ac22aa18ad662b618b6964a8992d2e4daaa417a906ea52a29c54a744a9d15a8076a076a84d6ada5b01aec4a8b1422cdaa06550458a88a862ba5a715a9c6eab19ac42a0657823a50a564454b116ae1a1e872a22235908ca423392a224c2b932ac195808d802958870b2c0730657045aaa4462a118 ++
      wordBlock 18 10 0x909d8233108e8e2b58909ceccab052a015ad065401992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible30Modes.m826.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨53,
      wordBlock 18 54 0x8d9844c9116a61cad88ac222f488e824ac992d2e4cad936aa902ea76b2ada5b01dacceab36aa23a18aa762aa592a369068a42a29c56b02a015ac0657823a50a56442f28687a423392a224aca930ae4ca8a83c6ac60056a0199008e8045a8868721cd4a7352a075ab196c0730635044ca1152845aa88bc6a070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible30Modes.m826.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨54,
      wordBlock 18 56 0x92a3ac52b0a6604270112a044c98735622b088bda23a08b3964a8992b264daaa446e9c54a76b2ac64ab696c12bb04cec468b12a2c4cdb36aa22e18aa762aa592a369ceeb02a2c42ab142ac52a056b018d608e9445ab8687a1ca888bd6423392a224c2b056a0199008e821caca83d6ac650665022f1116aa1cd6a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible30Modes.m826.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨55,
      wordBlock 18 54 0x109c8227008d9829180a56c4270872b62a998aa862ca592b264b4b932b69528ab192ace5b1336cc6ab34a8195408b862a9d8aa962ae592a369068a73baac66b11aac50a06358454b888d6423390bca4c2ba83c6c072b03c818d008bc044c8868721c2ca447ac0730657022f11132a1c2e872ba9d16a81c2a0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible30Modes.m826.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨98,
      wordBlock 18 60 0x681d9aa646aa65aaa16ae8dc07672d2dcb8ba446e9c2ca71529c6ca744a9d15a81daada5b03d6c1abb1326c4cdb36ab111bc5b5b1712c5d5b209dc8d932366d02b7412bd18cb4689d1a3b470a66071985466171aa1d6ac75ab9d72a369c2ea72ba9ceeab19ac50ab14ab1713c8a8722b1d18cf4673a83c5c073a83d6a11dc42b9aba5a735b474b ++
      wordBlock 18 4 0x6627ac46bc8cd5915e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible30Modes.m826.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨99,
      wordBlock 18 52 0x6a161a8986a6629caca744a9dacab696c528b16a320b5c847b22a0c8bc32364c8d9b42b0d0cc346cad1bcb470a66071985466171995c6aa75ca8da70ba9ceeab19ac46ab142b4633d19cdaba072a22c0f2d1a219990701ce911ea81d6c4c8c447b115ec5c5991a8681c1aa65a735aa0f0c4463474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible30Modes.m826.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨101,
      wordBlock 18 58 0xc9cd9985866649a85872a269528a73b29daca83daa11eb11a2c4c9b1336c508b14a310adc5b5b2035c8277211ec8bc32364d02b742f0d1a27468ed1c2b4749d1dc9995c6a875aa9d72a369c2ea72ba9ceeab19ac46ab142ac52ab16ab22a1c8ac722f16a9829cd0c5c41aba1a83d6c4c8c42bb111ed1d299994681c29cd6a83c32361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible30Modes.m826.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨105,
      wordBlock 18 46 0x6a661ab6172a2694e8a744a9d94ab19322f0d0dc346cad1bcb470ad1d25985466171989c6aa769c6eab19ac46ab142ac52ac5c4f22a1c8ac74733d1dcd9990681d5c0ab72a2e911ea81d6ac65b1323111ec5c5b2360d02adaba5706a29cd6a83c310a8c8d87468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible30Modes.m826.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨106,
      wordBlock 18 54 0xc98d9999272a269ceca76b2c12bb12a2c4c9b1336c508c427b10adc456f16d6c83d722b0c8cc32364d02b74173d0cc34370d1dc9995c6a875aa9d6aa969caea73bac5aac5c4f2231c8a8722f1c8cc7473372a231710d1d21aba1702adca8ba73532360d1d2990a866651c0a8a44629cd6b132b2118c8563468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible30Modes.m826.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨108,
      wordBlock 18 57 0x2c46b665619992681d9a8986a561ab61701d9ca8972e2e9c54a71b2a135ab696c4a8b14a310abc456f1712c8a832364d0ac34370d1d27474e66071985466571aa1d6ac75ab9da70ba9c56ab19ac42ab142ac5aac5c4f22a1c8ac72331d18cdca88a7442a119c5c432119d1a21c1ab72a2f115ec8d8190a8702a29118c4563468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible30Modes.m826.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨112,
      wordBlock 18 58 0x89932264c8cd415ad0664c44c98686e2234888da2da592b264cadc446f115bc5d5b20f5c857b2364c8d9b2631d01cf40add04af4173d18cb4689d1a3b4732d1d38458a8aa762aa58ab962ba592a364acdc5c4f22a1d18cf473306578454b116ae1a1e908ca4233930af115c8a8664c2ac42bb115e08bc445aa870ba1cae88bc7474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible30Modes.m826.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨113,
      wordBlock 18 47 0x21cadc81d7209dc8d932366d05cf4270d1c2a2a658aa762aa58ae964a8dc426320f0d04c34633d19cc15ac0635823a510bc8454b8687a423390bca4a8892b224c2b932a018d00664022f008e8044c8116a21cac88bc3115ec5c5819941132a1c2e8735b2118d02a3474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible30Modes.m826.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span826 : BetaIrreducible30Modes.m826.Ranked models[3]! BetaPrefixes.p331 12 42 :=
  (((((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible30Rows14
