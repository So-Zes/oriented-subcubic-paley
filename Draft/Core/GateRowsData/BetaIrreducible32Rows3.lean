module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible32Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible32Rows3

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0xd43cf5314d59c756a9d80d7614dd9a0b66f26c2b9b8426e649bba1741cdd8837664dda6476a25e1ad7a109e9927a991ea8cac3dab4c9ad406bc62af34abd12b41ced11bb5326dcd4b9116e4cdbb192ed12ccc1b3366cda27515bd4a135364d5c47611dd8d93674a742add1ab781d6b11eb81d6e0f5cc579b8826e985e882ad106dd14d4c13668a ++
      wordBlock 18 43 0x1b81a6e56ad429b56a6dc2cd88d362f4d98c9ba8176911eb4c7ad72bda2af6aadc44bb40b3681d5b4756f1d9c09dba1bb353374a6c079b1a66e905bb5976905e15d7a229eb1cac6bab461af2aad02bb434edd04b76b2ed04bb473301ecdaab502b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible32Modes.m1244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x1a20a3a6196bce62749b22b301ecdaab502bd4c535671d80d7631c0cbd834c90d52435a90e348399214bd0536414e9054c915524595b1664c63a4196b468d21a56869928c8da32868cbda3ac98f34a52849686e5ac99a8726cadcc2bb3286ccc1b3366cda273712d5a2760add9d2a3a1996b2e5c2c972b3311ecc57b368a0ce9858d38f2ab615d ++
      wordBlock 18 50 0xd84546445968c65c64975926c649b64a6d959b68a6da49b6975073d499058cb8f22a5a61d81d76632d99c832660d58459031a32869028f68a5d949b0766ccacc0bb3266cdd875033d444f608dd89136702968725a8b96a326c2a9b3533711cdc5b374e0d104391a1510458f3189d0655d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible32Modes.m1244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x5b5356d5dd40af50f3d4c535671d5aa7614dd89d3631cd9a0b66f22d0a4b5a92d8d8b79235404d71136e90e5ad39e48ea1c3ae9136764e1093c2a4f1893d6255d25581b5610d595b571915d645a1096d64cc2bb3286ccc1b3689d456f5689d5c44b7962e864bb1936c7136714e069395a570b16d65cc47b315ecda2b50ab3ac715671d85776304 ++
      wordBlock 18 42 0x4e528b62a39334e5a53aa30eacc5b3496d92d41ccdacb3a8d36075d859762342dea8d481368cce4854f6a95c44576516c1d5b5733266d40cf5113d49d0b71636870dba14d8c56c2a352a4db1439534e68a39bc8eb044d98558d3576b166f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible32Modes.m1244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x319d918a8472b528304b57546895222148a8532b6122884c4213188744a23188ac6e4af325b58971626d70a6f12ac64ab592ae84c4a831b28cb4b45b591918465611c2c4765126f14b1952da5519c946ca51d294daa86d721cac873521dac889c222f08ad662da5909c24a8b92d2ccacb45e591d148a9862d6526c712671932a8aa6151a2a1d14 ++
      wordBlock 18 52 0x293c149a884d60a7a6535361ad329bd8aaf12ae8d474e51ea94dad86d6e1cd5875724dad291d4c54d329cd16ae4634d48ab84c7a23a68b47495ad25e48a43529460aba4316b5295b4b5914749520ad487084aa21a1b908da42f6928ce4ac931321199088d80941825eb8a460291c0a6762a990c470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible32Modes.m1568.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x683d9aaf1703d9c8ca723c9cac9a456ea15ba9186a561ab592c14bb152516d6464411958470b11dac4a4612da551b29474a536a9902e66441991866d71a01d681d5a9186ae85c033702ae901ea40ba94a8a73529d94a81d6a0f5ab196ada5b00cec073b36a998d3b15351796472b11d14660619b1c683d691aea50a2c428b32a92d6551a29cacb ++
      wordBlock 18 39 0x127a668699191252529991a6686dab1b6ae8ea51db36b6cd4d51d254833521c1aa646ae91c1ad721c1ca89a446e9d12a846ec4c945c59911e64579a11d6a8669c2cb02aec5a8462a11cad4a0c14689520c14888522a14cad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible32Modes.m1568.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x120cc48cb84c421d128ac6e42289322a915ba856ea461a91c6a561b052c14a806440195808980227008bc0236008e8042701122045a8868721b5c870b21d948898222708a8662b618b6964270936aa902ea447a94a8a73529d94a81d6a0f5a8476ac65ab696c073b1222c54d8a9862b198b596915ea46baccaa908c24acbb03cc281886c721d14 ++
      wordBlock 18 40 0x116a449a8a764a131684e5a1d150664823a40a56c42f61152445ad1232848f21252e1cad92a264cada5462a11bab192c076b03daccca8ae8690aea56a2c0abb06ac122e050b4181b0634c223608e98241d09594281b108d8454d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible32Modes.m1568.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0xc4e531792c8e9341ad642b99910666419b5c680d5a0756a461ab596ad85aba1700cdc0ab706adca8ba407a94a8a7352a01da81d6a0f5ab196c073b1222c4c8b36ab102ec42bb115ec5c5b211dc898326f1d00af4033d09c346f2d1d2998d3b153723a6660619b1c683d5a15d6a062915ea46ba9428b10a32230c99c740f3d06adcacbab5971796 ++
      wordBlock 18 20 0x6a9929d12b332b10add1a2747496847690aed01cdc0f672229c8ca723c9cac9a856ea461a9586ad64b15271314⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible32Modes.m1568.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x1232e131886c6e1d128ac6e422892bce4c8ac46b71314c4eb31792c869414a8063401910064601958066402260089c022f008d8042701122044c8870b21cd4876522260889c222f08ad662b618b696427092d2f10aec457b16d6c5c5b201dc84772260c9bc74033d02af4270d1b2a2a618b5972671d03cf41ab92b2e4caac8574281886c7311ae ++
      wordBlock 18 24 0x126a0295b1152642a890bda4ccac42b746898b197407304e5813ae050b4181b0634c23a6090742435095742565108d8442d11534482b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible32Modes.m1568.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x522214cadc46b71314c4e5323a4d06b494a8256a0971626d70a6f12ac64ab612ae84c4a8316a0c6f232d2d16d6464411958470b1263149bc529184b1952da5518c946f251d294c2ac40bb10aec457b16d6c80d7211dc8d83402bd02af4270d1bcb474ac8e98cacb472b11d14c99c740f3d06af423026c7118184b597215dd1a28a6712a9871796 ++
      wordBlock 18 25 0x148ca525289518290d54c2dc4c60c54832a2d18d0473532075d0bc097ae26c50a418291c0a6762a990c676472b526614a0c12d5d51a254830⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible32Modes.m1568.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x5b5356d5d948c2530096b4e5af396c4e63009ab2e6b1b9b468b4292d404b5a92ee84d48135bc4d79139414e6ca3a870eb4c3ad7138424f5893daa558c556f15610d59135765166ca59d2968425a56a32868ed863c2a8f6aa528494bd25cd49765262849ab326b5c39534e68a5620d58d35745233068ce9a3a612d104ba6135105668a5a20a5304 ++
      wordBlock 18 22 0x369cd36ae9b474e4cd5664e33662d0a0b6662de98b7ae359d8d796369d0db0436c50e4404e2013cad4f59558805a0616c8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible32Modes.m1568.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 18 60 0x5a2016c855b2356d4d6c699ba41743d9dad176bc5eac9af592dd04b856ee549bb41139024f0a93da24f6a959035765166ca59d29691a6c0b9b0ae6e409bba1740cdd0737610dd9137664de01d7a109e9027ad72b02ead206b501af68ad481b7352dd94b8476e4cdb9415eacbaf59558d357451e15d7ac72b1aeaf2a9b1ae6e209ba615a20ae54d ++
      wordBlock 18 40 0x4e2a1583076641ea1bad0b6b16555e59e0cdac59ab4284d9993c2d558d958335a06d6d5c6c6b5d992769d1e08db5102dc44b846ee440b9402ec44bb409571155e45ea1cad0a6b5a94d98536a94e2013cad4f595588059a256818⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible32Modes.m1568.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0xb434ed471b856ee549bb57032660cd9834810d2a4390214910527414bd054811640c599318910648d1933469021a56a32468f0aa3daa948d25244949d252f4973525d949a8726accac0bab4a9ad406bda2af6aad073b7652e01db8476e4450d0a052301a062bd650d0a434410e208681a1a20a33a68e986b1aeaf2a858d3b74526b1cb8576e54d ++
      wordBlock 18 34 0xe102b4adb952035ad1664a528096b466a899b236d076b5102d500b910032861610c62841a10ab0ae0c8b8342d160cc641d1a06e330094c025af396c4e63009ab2e6c829b22a6d029b46abd64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible32Modes.m1568.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

theorem span1244 : BetaIrreducible32Modes.m1244.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span1568 : BetaIrreducible32Modes.m1568.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11)))))


end Seven.GateBits.BetaIrreducible32Rows3
