module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible0Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible0Rows5

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x4e4093daa55b4557495640d59135656d5c645765166ca5a409691a5b1916d646c0b9b9026e649ba89740cdd9037644dda8978075e9027a649eb4c7ad71eba4ac0bab076ac3dab481ad326bcd2af44abda2af6aad481b9216e48dbb34956a97a3cab5594da25391a576b166f26c079b91a6ed65d02b780d6b01eb40aed15bb52a6dd64b76b2e035 ++
      wordBlock 18 60 0x7452deb63af656e1a54f0753c855a0cee14b4f69559025652deb5bac35abdad6eb46d14bb753136464dd85583357111695b6c2b5b1ad6ea06b066ad102d076b53c6dc44b846ee500bb40936d64e4493d925646d5da45a4496d945b695db4c76d72e5adbb656eda54da053cad59a256c85743d9dad176bc5e8caad586e15bbb57136364d9d93749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible0Modes.m2052.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0xe408524414d9054c91640c59131656c624418e9064851923469021a64a32468c99a32f68ea263ac98ed863da28f6aa5244949d25a1b96a265ac9976526b4c9ad72b4a9ad326bcd2af44abda2af6aad11bb7192e01db9216e48dbb192ecd2bb448582b190d63d1aad56454a91606c6274976b26274ac07ad02bb456ed549b7592ddacb80d6ed64 ++
      wordBlock 18 60 0x9ad8ebd95b86966a339ac0ee4700cb58594b8cb5a5270ac358341db452ed163b753035ad1a32a3a818f0b63cad94bda5af1b41dad0f6b444c32761a44a3276969925b4c96d8e5b6496e926d949b696b489b92b6e5adbb652ed95bb694342d160cc681b1a3ca321e96c0e63009ac6e6d029b46ae15bbb532ed5c0c91832660d20434a90d52438d2 ++
      wordBlock 18 3 0x2d0d68f6566394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible0Modes.m2052.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0xd4e51b9926ea25d9037644dda6476a25dba478075e1ad7a409e9927a991eb5cac0bab0f6ad206b4c9af34abd12af6aad481b7192e485b9236ec64bb34aed12cc91b3266cda273712d40cf515bd49135364d5a2756f1d5d276244d9c49e8f2ad56753ac6c079b8d26e469bac96ed65d02bad526d02bb52a6d549b76b2e035cc07b6035d8e9366f2 ++
      wordBlock 18 52 0x7ad8ebd95d5b39d83378695ea1bac35abc2db9077322ed452f56366c359bad1b452edd4cd869767a26c6b5ba8176911e08dac19ab500b43dadc44bb40b3681d444f615bd8a03670276c6ddb4c76d6eecadbb696edadcd9db36d6cdbd9d0f676b45daf17a32ab561b856eed4cbb57331adcde8b37aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible0Modes.m2052.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0xd52438d20e6485244149d053641532455491640c59131656c648d196b468d21a40869928c91a32668cbda3a898eb263b618f34a3da2949125a1b96a265ac9976526b4c9ad726cd2cc91b3689cdc4b3749d40cf511bd456f5689d5bc760add891366ca0c878582b190d63d1ad4eb054a9189d23b59976b26274cc07b502bd86b76274d8e936792 ++
      wordBlock 18 60 0x8f65730d6d5b3a6a339ac0c594b196963dad969126b4bd452f5676d5b5b56f6d5d846833d865761a5d9e8a3a818f0b63cad9a86e6c859b32b3681cdaa75113d8237611bd856f635cd9c0a5b4c96e925c649b19332f6cd9db36cecdb5b52640d0b43559148d8641d1a06c68f296c4e6b1b9b40b31adcde8b37aad4e5356a90c91832660d20434c9 ++
      wordBlock 18 1 0x36163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible0Modes.m2052.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0xcdb3b36d2cdb5b36f6d9b48b6462d998d440359d8da44369d136a94f2b5582bcc6b733a4d4e50b4812d2a4d6f136c6cdba439214e48d396b4e7923ae913da24f6a956d15640d595b571915d645765169025a4696c64cc91b3266cdc4b3749d40cf511bd456f5274d5d2753ac2ed64d4a936990e6f24e4695dac59bcb301ed40af61add89d366f2 ++
      wordBlock 18 54 0xd858ceb634e3293d9555b3b30d6d5b38b41d2d180b518358b8d6463a8cd3c1d4f215562e5a22333185652d6d02d452f6195d9e88db0336c4cea1b3ac6d362e4f0b5583357111681b5a56d6d4c5b5735113d8237611bd856f635c2ea24bac936b24db4c4db2936ce4db593cd255b256d125b6556da5cc9db32f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible0Modes.m2052.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x51bda2274889da236429180a4702a46942745222148a884c421318852a61ad1256b497122686c9b1b29bc4aa1b316b4cb4b45b59181b4656d1c2d476512636499d9295b4b59146ca536aa1b5c870b61cd288bda2b598b696423690bda4c2d932b4ca7445aa62d1a252a49b59299d8a6f2319d8cb4c472b526f24a4694cad86c6e2b1b909d24dac ++
      wordBlock 18 57 0xc833448ba241d2a1c142a885462251825074981b2646c999226c4ca4f12a06caaf1488d9227648d9126664a0cd423651ea949aa850b61d5c908ba442d912b644c992bc64c8d26b44a07649e8940ad90eb24d4c240b8a918300cd203549d854270852a2402b93328c4a9312b4c4c931bd8c74932a2517124646d1992474491dad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible0Modes.m3834.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0xb06b6c42db12b6c5adb30b51b59509d1488872329c8f2736b296d1a7572a559a9586a6f246441195b470b51d94498d926764a06d29184b1912d64518d9467651d254c2d536a990ad66d71aa646ad65aba4702b5ca8972d2e94a8a734aa076a83daa11bb01dac0f6b36a916a966b45a8f2a5566cd4c472b526f2532b5a0f6703da915ba856eada2 ++
      wordBlock 18 60 0x46c4d941da48b92b1b650b5c42d529d1a4f1a9d852236499992a1b4ad8dc833a9076c67652a254c8d68bd9c4c9b1d252b6152d2d94a866e51c4a872221c9aaa546296d6b1b29179246469191b466491cd24744946f66606d991b6656d9a1b66c6da033680d9a81b6a56daa1b6ac6dc035a42b691ada50b695ada72b69dada807aa036b00d6c036⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible0Modes.m3834.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x86b46a561a9bc815ad0634819100656c199208980227008bd8236408e90295b1122044c91152445ad8686e1b5c8765222f68a86e2da5908da42f692a264c2d936aa911ba52a29cd2a7652a076a83daa11bab192ada5b01dac0f6b36aa9559b3530142d052a4181b088d8281b108d84274110b61b1b8744a2b1b909d24b4ca456e94a9a856ead64 ++
      wordBlock 18 60 0x86e5220f6900d640ad908ba4c8da634a991aa646c141d0686c2a1b108ba111b8846e43ac93532995baa56ead5c06d7026f10ad8448ca840ba122e880764ccaaa4602274112a6227688d9223a48ae922c64a40b690ada46b695ada70b69cada80dac035b00dac0adb06b6c42db1236ccad048b81b590907426f20a3c843ac120cc4b4c84c421318 ++
      wordBlock 18 4 0x906b41ad112b2610ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible0Modes.m3834.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0xd00db40f6d08db42f6d18db4676d1bd994a96b689c274723c9ca74a5b46a559a9586a6f2aa46ac14bb09d313acc52a71b59ca46b4b4c642b59918666499b5c6a991ab616ae91c0ad72d2e911ba52a29d12a81daac64ab696c076b1222cdaac446f1712c8077211bc8983468966b45a8f2a5566cd4cc9e8b43ac683d9c0f6a456ea15bc46b741ad ++
      wordBlock 18 59 0x19c2db18db2a1b7332aa761c6e519cadb19db2b1b67349a2f6a656ec749cae9345ad6406d902d6456d981b6646d995b66c6da01e680cda0366856da81b6a56daa1b6ac6dc035700da902ba40b691ada50b695ada70b69cada806ea01eb00b6c036b06b6c42db12b6c5adb32b7102bc40b7201bc80db20f6c88db2276c8bdb2636c99db4035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible0Modes.m3834.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span2052 : BetaIrreducible0Modes.m2052.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span3834 : BetaIrreducible0Modes.m3834.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))


end Seven.GateBits.BetaIrreducible0Rows5
