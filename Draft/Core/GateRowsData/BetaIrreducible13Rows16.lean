module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible13Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible13Rows16

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0xcce935361d846361add8e93674bd9e48b42e2d204bb6135bc4e6ca3ac68eb4c4e11939024f5853da2559d156d15644d5d9459b29681d5a40b30a9d40cf5244d4c0f56d1d846b615cd8a176302d9d30b4462e998d444359d0e44439328ea8d4e2053ca955c4d599459a356885cc6ab33a2d4bc75633d5e50b5022d6a8d713394096844ccd875281 ++
      wordBlock 18 35 0x136355b0af3035d4078b6f1cdbdb5246d5b5b630335118e74b4e2155cd6cce9761ac3686cdb1b4d8d96c2dd456f5300d41d0b4402ee94d676396a8ea643ae9538804f2b5588056571674b5a20330a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible13Modes.m1788.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x52d8e148885b3a40a890bc644ca92a349500258d89a1e26c609ba429400a5ad298d4ab18310acc50032c6d1676460791840498d526704a1012959519c148405256d4c2b84a021a1e872a2223588a022cad90a0242f2930ae4ca829c4d174b5319a1a8d29c414c6086a222a8d2a874aba5316a8c633465711c2e518cd474b870ba1cd688bc62a1d ++
      wordBlock 18 46 0x2a651436185328a7942a6554363535861aca2407895ad26440991828074a9182ae90c02b440792260489c1295b4b591402b500cd427051d26101e840ba14a88734a2035900ae42f69122244a831c411c608aa209118256a899942b655207048d85295c4b1994260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible13Modes.m2760.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0xa51129446a7182c11ab140ecd134a8754b63530b994886b655c260716a9ca8da5b3aa2f1a9b46a910b09811676460791840475912635499c1281d4b0b52d61519c14c2b662019ba4706a9c880a43da9500a7442a0f1a9402c500b3449174b6a651cba5a532aacd6471994c6066a21aa8dab442cc60470b9463351d2d90a8702a29118a81c2a118 ++
      wordBlock 18 44 0x68a16c303499d1924664999928068a01a485702a696f6a81d2a300b03c6c2f2b240d43614a1114d6168a06c71348981295b4ad65403351d2594a866649a270712a1ca89a446e96d6a64629d12a846eac64b1326c6f2459d11c60661199a66682a5a885⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible13Modes.m2760.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x5b382ba50b654474b12d8e10a88522226d1902a242f1918ce4a8d930ba96ceaa442ac6604e9015ac0635823a5096b429591256c499284a021a1e872a2223588a022ac9908ce428092a224ca8a54029d10a83c6a500b140014ca0a650436186a362cd6a532814ce0a6561a8888a069c66b3180195c116aa1c2e8735a2a1da4462a070a8462c070 ++
      wordBlock 18 45 0x2ba412d244b61892222635932a69900a81d2a670aa402c900b2442c91305d2c1ace09e561acaa6112c713056b423a4115244b4b8407a1cd2880d6402b90bda44a891bca4ac9a5b5a9d12a846ea270ab192c0f6b1326c6f288a162a88a41d29c60b140ecd13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible13Modes.m2760.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0xd2d2d98466a2169446b140ecd13c8a17268d65221ad95716a9ca8d7368a96cea8bc6ac66b09831713c65732910d2d8d9076646b19880686b5c1aa7220290f6a83c6a500b046ec500c45731300c82b72300d056f430066a35a99472e9694caab35b2713d0d85aa8d729829c66ab4431688d1c4da070701c1c0a8a4462a070a846310a8c446340a8 ++
      wordBlock 18 55 0x19daab1bc72b5cb0c0d91aa649199266681d1a5ad6b6b6911aa4bdaa670b03c6c913b246f111ac85732485c923724add02a74903d256f4b5b6a1129502d0a059992676519dac681d9c076712a1ca89a446ea11ba89c2a6f1aa462ac64b03dac4c9b1b2ac6f2c42b714a8c5c4b1918c6d73215bc8d932b59cad8740ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible13Modes.m2760.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0xc8a17268dd0c0b471009b442ba50b6544b631368a1488868764633930bb1488c5c4f1b4cd2d8c12f6056b018d60952425ad0a564454b84a0212f68687a1ca8888d62280908ce4a88930af115cc4c03230005328299410d861a8dc5d2f43610533828d10a65622818aa371688c9c4343630657022f1116aa1c2e8735a2a1dc44632118d02a3474b ++
      wordBlock 18 48 0x768b15020ae9246f1c9d302d9412d8616ca89202263591203111ac64032485c92372500ca4034500d2403491312e941ace1358e1acad140819920765022f608e9042f61152446f2840ba1cd2880d64033912a24ac9c5c4b1918c8d932918cad8744a8d1d274b4b8aa222ca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible13Modes.m2760.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0xd1c409a1d298cca910336891b4c481c12c66501c1426052d8f1488c6d332910d2d8c942e256b0963625e509a1e26c60a500296b4ab18310acc500459d9181e461012635499c1281d4a565467052101495bc82b72159c8c032749d0c034688d1c48cba545d2f436129c40a79531c4d4c602a874aba5318cd1c2e518cd474bc42a31118d02a3474b ++
      wordBlock 18 49 0x31902276a8ad9426c68c90032648cd92441d912464499b111acad2749132a650950229e50a9952b4412844c6a232a8d24078902e26460a035298d8aba4300ccc636440b92035489c1427051d254b4bc42b71910cad6740add12a34b4b3140cc71032c691c60c82a72285d046b4302⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible13Modes.m2760.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x4c0793361540ad6035589d1674b8c07a502b952a65cd699328b42e2d8d8b7922ee88d50335e50db1b36e90eb1a3ae9137494f58557495656d674c5a0756c2d5b59232f68f34a5ac99734662859ab2a6cad2e874d5aa398cd395c570b966338e8765c2e98bc4d5ac398d4eba54e565574b570ae3cd6970ae5ca935c4ce5024f0b968448ca066a1d ++
      wordBlock 18 50 0x38468e992541d153648c2a634c92c4616070942a0b81e350b931594e0756074588d634ca950ae60f2988ccb5ad358d8d91337650e91a4c9993b614f0b55274559d9695b5ad72302e8d2a6503394bda56f199216648d99b2a6a1b3ae89574c8f344b01e2e468bba5340acd994376b0e035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible13Modes.m2760.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0x6d6a9b8446ee95d4a9b4bc6d502b5c4edcd6b8462e6f24d9d93d6155d25595b5a0756d646c2a5b1aa6e119b8816e649ba896ee89d88176a25dba4786b5e8857a649eba4ac3dab4c9b41d2d0f1b446ed444b540edd13b84695c2e598cdd0a8781c2e0704e079395955d2d595c570ad6674742a5d1ac781d1e9947ae96b4caaf3593c2e76652e502 ++
      wordBlock 18 52 0xb4bd96c2b78e895b6356d91e5ad7b68ab6f6adc4ad303b51193a1d4e0753a1e588d5d5ac796aab2f1b8bc932664f0b5695b6c6b5b2466c999b4816d2a5d07674911d27479236b246ac99ad0f6b4912d500b5b46e11bb9b2ae90255d315d61786a9eba2ac3c6bcd14cd85502b580d5674b5a875b281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible13Modes.m2760.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 18 60 0x19bca502b958ce6035b41c2d713b6112dcd6b8462e274b9bcae8440cbd833a20d524399214e9055491656c63a4196b632f68eb263cd29686e5ac99b34ab4c9af44ad074b446ed444b540edcd10e57055aa8e8765c2eb81c032f1156b065aa8cbc63a1e8f35a5c2b98bcab11aad32ae0740cd84599419328695c8ca063c2e9a876b502af19ae502 ++
      wordBlock 18 45 0x2b8d1940b836d616d306da5adb5ab712b511ae503998cc574b1ae9650a9972a260f2988cc35ad0ed84695b8c0ba3cad940ce52f6980766a1bac99ad0f6b49d2d903b644ee11bb9b2ae9020d33838d10e358536318e8863a51a6563aca8f346bcd10ed645dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible13Modes.m2760.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 18 60 0x741c1ddacb4bc6dcd6b8462e6f2cc2a33b59d9d2f695c6c1d9b0a96c6a9b8466e205ba66741d1da8976e91e8857a649eba4ad11ab4c9af44ad074b43c6d11bb5112d503b846aec64bb44b30a9cdc4b3749d4c0f5364d5d2760add846b615cd8a176302781c2b118cc46350a87a652b4cad4d85d84476651ea8daf19ae4cab940b3281ccd875713 ++
      wordBlock 18 55 0x1b5adb4bdb695b6e215bca976119e5ad7b695edaa7b6b6b2f6adb5ab6f1adbdad446b59d2e503cca17595bd6d2f5b5bd6d736303dac69d5ac796aab2f1b8bcb3959d6571b1ad6c919b481741d9e48579236b266b43dad244b5402d903b644ee11bcc2b73300d644f615bd8c03648dda409eba2af347574c6d6a9bba5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible13Modes.m2760.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1788 : BetaIrreducible13Modes.m1788.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span2760 : BetaIrreducible13Modes.m2760.Ranked models[3]! BetaPrefixes.p33 0 10 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))


end Seven.GateBits.BetaIrreducible13Rows16
