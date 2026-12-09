module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows7

def input0 : Chunk := ⟨46,
      wordBlock 18 60 0x969429180ad642da5112a044f0116b448ca1234049481256c4993126aa128084aa212d6852a216d68686e1c2a88982228088bda23608a86e2b598b0762da5900ae4033902ae428091b2a4ccaa41da94a8a5b5a9716a63429cd2a8076a035a81daa270a9102a4c8ab476ada5b00aec033b1222c4f0b332822f008d80295810bc242f092a2ea11d ++
      wordBlock 18 47 0x4b93aa322c7110499815000a4002b190ae8c45001246e10ab84d821b5b8764a20f69022e40f6a40b69066a499a9306a61029c2da718a9daaa806ea033a9222ac2db10b6c840b2322c8cab2342c8f0b244c1360052a01558056b416d606648199308bd824c8095202559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨47,
      wordBlock 18 60 0x952025a1096a426f10a4602ba111b28474a1232848f21256c499212d2c4daa840ba121e84a0212a884bd214a886b521cd287652223688a0223608a8722a898ad662b618ae86402b902ae428090aa2448892b264cd2a407a902ea41da911ba52a29518a64429c2ca71929cd2a76b2a073a846ea4f1ab192c02bb12a2c4c9868721cd492a2ec073 ++
      wordBlock 18 60 0x905382af412c6ea873ab072c310054001792089d829000ae90450011b2446f1121cc49131246c4ac984d9a16368764a1daa88e922acc8ad722ba48b0722c648b5922da49022e46f192bc64b5ba419a96d2a634a9daaa807aa266a89daa488b0c02c6c9b210ec873b232ac8f2b244c136604e9014a80556018d206440195b0664822f408e9024c9 ++
      wordBlock 18 1 0x4b13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨48,
      wordBlock 18 60 0x932425a509bc42ba10b694427010ea044a81132445ad1232848f2125684993126ae128084a1212a884ab214a88686e1ad486d721c2a8734a1d9488982228088e822ac98abc62b618b696403390a0242a8912224ac9932b64cd2a510294a8a72b29cd2a744aa01da9102a475b00aec033b01d6c11bb09c015a80664045a8a7352a075a8476ac65 ++
      wordBlock 18 44 0x12e4e208d902364b9304aa0179206e90251d0ad702ba411b244749124684b4984e821d92882b62364892362acc8ad722ba48b59240ad92bc696d2a5c4a9840a634a9c2aa9076a48daa102ac2db1b26c840b21c2c8cab244c13a004e9018d2066a022f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨49,
      wordBlock 18 60 0x969428f00a4602b61109c045ad1232848d012348495b1264049a812d2e128084a1212a884ab212d0852a21cd287652226088bda23608aa262b618b2b646ca932b690d6a43da94a8a5b5a9716a63429c64a72b29d12a8196a11ba9196a4c8a9462c075b1102c488b13c2c672056a0199008d80295810bc044c8116a222f090bc24a8ba81d6ac65 ++
      wordBlock 18 38 0x12c4ea8c8b1c441ba40ac642ba41240c491b842b6136084e821b5b882b62a8c8ae922c8d9022e40f6a51829c44a718aa48daa3c2c475b2102c8c8b2342c8f2b310813a404ea016d6064601d9408bd824c8093c02559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨50,
      wordBlock 18 60 0x93d425480968425a909bc429180ad8444c91133446ca11d2848f21256c4992126aa10ae848ba128084a1a12d684bda14a885b5a1c2d872b61d94880762035883d6228088d8226318ad662ba1902ae42809122244a892b264cad9332a901ea40ba90aea52a29518a5b5a9cd2a76b2a01da846ea4cda9402a918b03d6c11b115224a8ba7352a0f5 ++
      wordBlock 18 56 0x12c4c2af411e444af112c6ec310b1c44150006e902ba41140046c91244c4ac984d821d92876aa221e8ab322b5c8b3362d648b692408b903da46f1928c64af1a40b698d2a70b69daaa8336a48dab0b6accdab692c08bb1b26c6f1b23cac913b30b4136004e9014a805b58191006460199206d7022f408bd8235808e9024cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨51,
      wordBlock 18 60 0x969425ad09bc428f00a4602b590b6944270113c045ad11d2848ca12340495a1264c49ab84b5212d68686e1ad4870aa1cd2876b2201d8898222f68ab262b618b696402b900ce46329286e4ac99332a9076a447696d6a5c5a98d0a744aa01da81daa11ba9102a470a9322a4c9a9476ad1dab696c02bb00cec470b1b2acc2a10bc222f090bc29cd4 ++
      wordBlock 18 53 0x220ce90358146005ea84b938758a40ce92e4ea8c8ab3301266054001ba40ae90474912b2610d6843da1364875721d92883da23648ab322b5c8ae929316a51829840a718a9daaaa102a8f0ab0b6c6c9b2102c8c8b2342c8f2b244ecd1a04b5813ac056b41918066481b5c08d9023a40932024c9093c025a1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨52,
      wordBlock 18 60 0x646019920664c23660952025490956025a5096b429180b69445ad126484993126ac4b4b840ba121c8487a122e84a0214a8870721c2a88d822a1b8a8722a898ad662c1d8b6964033902ae42809122244a8918ca901ea40ba9076a446e911da52a29c2ca71929d12a8076a035a81ceac64ab696c02bb1222cc2a0a5604548868724a8ba8476c073 ++
      wordBlock 18 60 0x11c461766905384b93aa1cec310b1c46c832054001792062a0191b076a822740a4002b190ae8c2dad121cc49021364a10ab8457a126684d9a1d5c875921d92892062a638a9922b5c8ad922d649022e4b5ba419a9115a499a9276a5c4a9c2aa71129daaa86b6a264a89daa300a8c62a488a9226c02eb0c02c42db210ec873b244c1366052a01558⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨53,
      wordBlock 18 60 0x10ea044a8113244549116b4474a1232848d2125284990126a049aa840ba121e848ba128084ab212d4852a21ad48734a223688e822a1b8a8722ac98ad662ba18b2b62da5900ce42809122244a891bca4a1b92b264b4ba40ba9440a52a295a8a71929caca734aa065a9182a475b00aec270b12a2ccca056a01990116a21cd4a7352a075ab196c073 ++
      wordBlock 18 53 0x2414e92e46a8880ab302af49052e98a8ab072c99005e481ba40abc42ba411bc44ac984d7a13668764a20ad88d922366892362acc8ad722ba48b59240ad92bc64b5ba419a96d2a634aa48daa1c2c6c9b1bc6c843b21cec8cab23c8136604e8013a4052a018d2066a022f40932425a509bc42ba10b6944270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 24 32 :=
  ((((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows7
