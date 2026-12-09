module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows6

def input0 : Chunk := ⟨7,
      wordBlock 18 60 0x641d9984066201991066d719ba468075a035686b5a8406a201a9186aa25ab59700adc03372101c8807264a901ea43da9440a52a29500a7192a01da80d6a440a9402ada5b00aec033b1102c488b1402ccd2c407b102ec4a031300c80d72260c8a032300c9d27402bd056f4270d0a034300d1c499accb358b2791643d9cb63ab656c15bc5b3b21ad ++
      wordBlock 18 46 0x6656ac5a9c8bd1ab4ca768b46d172e86acd4c5d29991a66562c4a9b16a32274c8bc1c8d0a952313a0642b9a075a447ac073c847740ab72442a488c49819a8c683d9a99072b25cba3a456e94c8ab356ad64b1526cc62c5d3b1792c8e932711d06b7436064079902e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m2026.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨8,
      wordBlock 18 60 0x5520181b088d8281b0a340299010d8043a0110b61b1b8744a2b198ac6e2cd5c5a3b1792c8e932711d06ac13640644022700932444a81256e123684bda1b5c876b2227088a022a898ad862cad8b6964a1b92d2e4cd2936ab1280c80772035c82b72280d00af4033d046f4280d1b2b46f28b45414880a440426084c02230090c024b63c5b3b4260 ++
      wordBlock 18 50 0x8768b2244088d044290646824cd876aa2274c4d8320f5c89d346f18b6524a6392d864ba3c4e83426608d924a8992b264c2ac847740abd1a2412440491812600499812740610018800920424850922028801210049031244212408491a1266849d24240c49031244c49831676c8900142d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m2026.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨10,
      wordBlock 18 60 0x532b7174ec5e4b2711d06af4360254009b5c290b4a500296b4a6f12ad64c50031b28c6f231c48c7923286ccb1b458d916d6461011918471911d9449bc528404b0b52da55206d48405256f101ec4a031300c4d9316d6c80772035c89c32280c8c03402bd00cf415bd0c0346f245a3894402522096ce29100c44032d8d28804a4412d95522034260 ++
      wordBlock 18 48 0xc8bd12cd42ad311da251b4548d05264f46d132e854843c83d72274c8bc346f1d1bd896ca25d3916ca4a3412cd54b45713a0c5b289792316a11958470b54c2ac84772364d02aca48529220a4a9524094903524414913c49131266c49d326c929c44aa6432e8d174e472b14689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m2026.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨14,
      wordBlock 18 60 0x4f2b55c2c598c968808e8665300970b262349ac6cb4812d2a4b7122ed84d6d135bc4db1b36e90e42d39214e48d39b28e7923ad30eb5c3ae9136764e4093da255b4556f155d2559035644d69025a4696c648c91a32668ed863cd28f6aa5244949d25a899ad30e672572b23b192d9d8bb59352a4e6f24da255dac59bc96cad8ed665b1b976b26274 ++
      wordBlock 18 58 0x35b38dacc4f6566b639b588b4455a20e53062dc58d6d64f69559935b1963da596a2e6b4b2d6b4d7113ac6d3c62559d9695b8ca1a3cad94bda6a1b9aa30b6ce2db44b6d62dbc4bac936d2cdb4c36d70db634db3936d14db596d945b6556da25b6956daa96d2e5b4c96d725b63975926d959b68a6da52d100d440359d8e6324e0693880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m2026.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨15,
      wordBlock 18 60 0xac47ae15b4dd253daa55b4557495640d59135656d5c64575915d9459b2969025a469b02e6c1d9b9926ed85d0337640dd91376991da8978075e9027a469e9927a991eb4c7ad71eba4ac0bab4a9ad326bcd2af44abda2b40ced4c9b8076e48dbb192ed12572b1e0f5ac57936894e4695dac59bc9b01e6e349b91a6eb25bb59740aed4a9b76b2e035 ++
      wordBlock 18 58 0xaf35537164f65556ceaf6553dad76441dba1ad216bc2daf6b5b01d6e865bb1976b31e033ac076d02eb46aed429b80ceed62558c556365610d695a5a56db0ad6ee86b501b41dad501b7352e11bb940136ce4db456d945b6896da55b6b16dad76d31db5c76d8de912bb652ed95bb68aeda5bb6aaedac4e2015c2c598c9d0ab743d9e075⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m2026.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨17,
      wordBlock 18 60 0xb81d6e0f50c91832660cbd834810d2a435490e34839921491053641552459031644c595b18e9064851923468d21a46869928c99a3b618f68a52749686e5a8996b265d949ad326b5c9b0b66cad9b34ab02ead206b4a9af44abdaab40ced4c9b7652e485b9236ec64bb4485429188d23b19ac578391a189d23b59976b26274b40aed4a9b76b2ed64 ++
      wordBlock 18 60 0x9499a6b639b18abd9594c1ab11db81cc32601a10869038c9823da59491a5a8bad216bdadbb18854a89b456b01db40bad0abb46ac33660d6a63cad94a0252f69a86ed076b5102e11db94165b4b96d325b5996d8e6d959b68a6da59b6aa6dadbb68aeda4bb696edaabb6b0342d148d855a91a068681b8cc0233068e8665c2c972b25d129ac6eb11e ++
      wordBlock 18 2 0xb718a3d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m2026.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨21,
      wordBlock 18 60 0xb856f311ed42adb9926ed85d0337640dd91376991da8978075e0ad786b5e9027a649ea647ad31eba4ac0bab076ac3dab481ad326bd12af6aad033b5206d4c9b7652e485b9236ec64bb34aed12cc91b3266cda273712d49135364d5a2756d1d5d276364d9b2ab15e6c079b91a6eb25bb59740ade0357a34ad02bb52a6dd64b76b2e035d89d366f2 ++
      wordBlock 18 57 0x1eb63af65756ceb806eec65cc0b73716d58db5676d5bdb601b6c075b81a6ec65dacc780ceb01db40bad0abb50a6dcacbb58b301dcde47502ed80cf6075d88d366726c2b9b1ad6e109bba17aa32bc62b41dad501cc2b75284d5c47611bd84776284d9d29db4c76d65db5cbb656eda5bb6aaedaccdb3b36d1cdbc5d0ab743dab11e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m2026.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨22,
      wordBlock 18 60 0x1a06e3a19970b25cac9ac6f311ecc57b31add42ac32660d2a435490e3485244149d053a41552459031644c636419214648d1a348691a1a64a32468c99a32f68ea263ac98ed863cd2949d25a1b989126b4c9ad726cd2cc99b3712cdd275274d4d935689d5b476364d9b285429188d23b19d46ac32360e46854a91606c6274cc07b53a4d80d76792 ++
      wordBlock 18 60 0xd81ce3d9596e8e6c659b58b367294c1b311d0d21435011620c64451a108690396a2e5acc9ad6f5246d58db5676d5bdb3791d40bb6033d81d760f5d99c835ad1664c695b8ca1a3c2a94bda5cd49a86f30add846f615bd8c03674a0c9d864ad96d2e5b4c96d665b639b6566da29b6926da59b6ab36cecdb5b36f2d899034290d0b4523618bd0681a ++
      wordBlock 18 3 0x35051a10c6883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m2026.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨24,
      wordBlock 18 60 0xcdbc8ba192ec64d42935100d67639114e6324e06938804f2b55883598c96880cc47b315ecc6b750ab2d8d8b7122ed84d6f13686ce48539234e6ca39c48eb5c3ae9137494f68956f15765166ca5a409691a5b1933266cda273712cdd275033d49d35364d5d276364572b351ab2ed64d4a936990e6f24da25391a55a2566f2cc07b502bd80d76274 ++
      wordBlock 18 57 0xdacc4f65556ced5b3968832dc58eb4b4f69556f6564415993573533711d491b5636d5bdb601bcde47502ed80cf6075d83d76270d8bd0d63639414eb1b4f0b556365610d681b5a56f611bd8477615bd8c03674a2db44b6d62dbc8da8936d2cdb4c36d8d36ca4db3936d14db593cd25b6556da25b6956daacdb2b36d1cdb4b36f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m2026.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨0,
      wordBlock 18 60 0x25c4897922686c9b1b26d70a63629bc4aa1b2ac6caba4310b4c4a8316b4c6f232d2d16d64606d195b476b12636499d926f14a06d29184a56d2c644b6954636519d94749536aa1b5c870b61cad8734a1dac888da22f68ad862da5908da427090bda4a8992d2e4c2d932b64daa26d64a67629bc8aa6449bc94689532b54dac86c6e1b598744a4dac ++
      wordBlock 18 60 0x313211990489d22360912a4ca8c32b31171145e462c628b5889716264609a1c2a460aa19316a11958489c126314a5612c65518c9474a852a21c2c88bc242f0912a24a8b930a894ad312b4cac946469191b4a46e22768a9922d64909d895a9268649b192a468c672472b126724a069295a509d214a98ac6642f4930b24cac250b494a8256b496d6 ++
      wordBlock 18 13 0x98d048e824548306ad115e883d498d248e9245492a0694234850a4991a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3808.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span2026 : BetaIrreducible17Modes.m2026.Ranked models[3]! BetaPrefixes.p33 3 12 :=
  ((((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))))

theorem span3808 : BetaIrreducible17Modes.m3808.Ranked models[3]! BetaPrefixes.p33 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)


end Seven.GateBits.BetaIrreducible17Rows6
