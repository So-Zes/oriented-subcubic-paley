module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows40

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xb911ae4ceb953032460cd9034a90d6b452441520458d21640c599218910648d1932465491a408695b8c91a32808ed863c2d8f68a5244949d2528094bda5cd29765262449aa266ac99ad326b5cac0bab4a9ad402bda2b41dad481b744add94b8076e11bb9216e5001a07a3303af58c39031a06e3b6394c025d959891a6b1bac0aed035b5216dd95 ++
      wordBlock 18 37 0x581616214658daf3a832600d2a039001510058401922068408f1923dac9764abcadaf6b2bdadb922032260cd8c342e148cc558519338681d8f0ae3d2a970565d139a87a6b1aac4aeb541af586d173b5506e05e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m1632.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x6ee91d84076201d90376649e8407a201e91a7aa25eb4c7ad72b02ead102b4a9ad402bc64af68ad033b41dad481b5402dcd2b744add94b8076e440b9216e48db9327302ecc91b3266cca033300ccd935033d49d35280d4c0356f1d5c4b6244d9a2767497ab3abd63d5e55b02b6e40dbb63740d5d0f676349eac9af592d035b5216dd95cc6b76246 ++
      wordBlock 18 27 0x1ba23b7057660e7a86deb5baf0b6bdadd58db56f676345e846ad40ee05eb911ae54ccc4af3303ccd8f5285d5e53619dd8e13678a6c6b5b8806e409bb61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m1632.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xd4a17619dd8e13678a0c91832660cd9033a40d2a435ad0e40852741520458d21640c59921891064c91952469021a56e32468ca023b618f0b63da2949d252f69734a5d9498a026a1b9aa266ac99ad326b5ccc0bb30adcca033300ccd935033d4a0356d1d8077611bd856f6244d9d24342b8cc0f57950e40c523694c025d12976566b1bcc6b76246 ++
      wordBlock 18 33 0x23a60d59d23ca9cc2a757710d2b458401a10069001a4623c64949c26240cc9835676d5bc8342e0e50c55851604c59951903464ce1a0763a238f0ae3d2a970566ace9ac6b312bccd8f50b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m1632.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x2d6b4bb612ee90d500358d8d6f135c48e48539234e5003a86ceb1b3ad313c2d4f1913d644f6893daa558d956d15610159035644d5d9459b2968405a409691a5a56f302ecc2b73266cca033300ccd935033d49135280d4c0356f1d5c4b601dd846f6300391195885d5e54b4402e990bb63359d8e44039b3938804e40d668959b396880d5e4b6246 ++
      wordBlock 18 24 0x3ab3b611ad4bdb56f22d40cba233a878ea5c4f0ad563557055681e5a11b31aaccc0f3363d42d75285d5e53619dd8e10b42d2d2a4b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m1632.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x48991226648d8d2b64840ae222688b9a40359123644c991bc491ac26e90cb0b45959215949d2527718b29640f29334a4cea28468a91a2b688c1ac445651751501d1427452d3210a9852a616d1883ca2ce2250b495ad25e549b1b2a86caa1e2ac6caba4310b4c42e318d5181b470ad281b4b58d4635518d94749870b61cd2888da2a1e908da4ace ++
      wordBlock 18 11 0x1260e8708e4c15326491364893249913266489daa316351953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m2604.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x440ad215c489912266508d6102b240b8991026e90ada531420c7923282ccb0b44571167046119185046159185846d711c60471a11c6c475512235500ae102e84a0216d688a96402b90a0246f22a469427488b88942d256b4971226c6caa1b2a878aba4499d9281e4b1922233888da2a1b908d6423626879181e499c14670872a242f2932a0c5ac ++
      wordBlock 18 11 0x1260e8488e4c1529634c99244911126444d90a70a26448c58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m2604.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x5315099928889a4035902a644ad26078991026e90a01d31cc0cb0a45d511850461591c6c48565274952102142e88076228088a822aa18ab262ca18b2a6428093348c79432e3111594758610a989bca2aca8b388c42d310b8c5ad318d526744a0794635518da423690bd8942e25e51181e498d5467090bca4aca2ac68aba251d321ca98734622f2 ++
      wordBlock 18 4 0x32649126084b1a24c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m2604.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x2a078c58d4654d4235850ae22e691324981e31c40c7923282ccb0832c2d1816461411856471811c6c475511d64521014c6888a022a888aa662ac98b0962ca08b296428091bca4a0b2a468cdac465454274852a61a9989bc8942b250b4971225e48c5ad498d9281b4a0792c644b5914636530b61c2d908d64236256b09b184a56642f2316b222f2 ++
      wordBlock 18 8 0x2688d260e93054a58d3264913645254e24c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m2604.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x28074c50331c28c73231e48cb0a32e29165645d511840461411c54471b11d644a162101e86a622035883c62a988aa662ac98b286442b912224a0b93348c78c32e311951475854c6c842a62aca8b388942b250b4971225e549a1b26c689b1b2a86cc42d310b8c635318d92636499d1295b518d4ab184a5652d6192a20aba2519d1474c872a61cd1 ++
      wordBlock 18 11 0x224c929c28a01e4807a142b900d640a9903c644ad913249ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible9Modes.m2604.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x276a8c0354654d227648d8d403588b9a40359122644c9246b0991026e709ba429400c5033142ccb08336a918504a1612c2552d2e102e8aa662aa08ab262ae18b0962ca59334a4cea28468a91a306b1195146d654074509d214a9883ca2ce2250ac9b1b2a878aba44606d181d470ad1c2d4a06d4c2d8734a22f68a87a423692b249a1e4a5651959 ++
      wordBlock 18 12 0x2a8394815843aa1c2393054c9924499913645254e24c9509109912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible9Modes.m2604.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x71235c5ad72656912aa44aea05ca817aa4ce49d259ba468275a8856a275a99d6b6969446a51ba94eea9326cceab344ecd2b45d454b4c6426594a968669a99a6b689cb8ca53a696d1b01b2c2744606d181d470ad1c2d499d92d63518d54636646a9999266655aa646a999c0a9702b6911ba734a9d13a81d2c4c9530aec0f2701d1c1aca83caa11a ++
      wordBlock 18 6 0x4983949534758d2363702d5c489⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible9Modes.m2604.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x71235c4ad461191a1e471511c60475912235500cd4b4b652a19850662019a5c669799a6466e919ca868e95a8986b695c48872649cca8a43ba946ca5b5a9710a71529c60a74a2c2f2b1422c528b19c2c6cab1bcacc68b34414b4c716b1cb8ca8bcaa6f2aa46acc6c470b526764a0792d64518d94676530b5aa646a99a911ba81daa11b646b1c074 ++
      wordBlock 18 20 0x44d8d1b634983993a570a16a6ce64981a48869236c303a8b8aa6ca48d8d2a1e4a9992b5b4ad714235652b5ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible9Modes.m2604.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0xa933aa503458591d644b0954b4b6417995ac661419a6066a61a19d6aa21aa996aa85c4a8a53ba9528a5b5a9c54a71929d28a9326a918b1422c50bb14a2c52bb3441175146d6594a966205c274716b294e9a5b46c274b11b1181b470b52636499d9281b4a56d2d64518d54636519d94749702b5ca89ab192c0f1b03d929594b181aa60a83c590a9 ++
      wordBlock 18 14 0x49839461571635495364991a48569236a508b244d4d54716312b6371235c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible9Modes.m2604.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x4759122604ad659850661599a5c669919b9c66e91a09d682d5a8586aa65aaa1709c1c8807264a905ea511a94eea5b5a9710a7152a4c9a99c2a918b1b2accd2b33aacd2a475854c6c6426594a966a65ab9a6b689cb8ca53a696d1a73a6a6f2aa46ac674499d9281e518d54636642b59992702b5ca89a81dac0f6498d52d61519d1474c6ae8a9cd1 ++
      wordBlock 18 10 0xa4982c70a73652a6ca702d5c48d716b6a4ceb11b91c6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible9Modes.m2604.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x7211a971246059403352d2d9846661799a6068275a89d6a675aa896aa65aaa16b695c2707264a9500a5b5a9710a9326a670b04cec468b140ec508b142ec52bb19c2c6cab334accea465451b59652a5a19a68e8a94e9a8bcaace24656d1c2b470b526764a06d281e519d94c2d646a9999272a26911ba734a9d13499c12959519c1aa60b03caa11a ++
      wordBlock 18 10 0x520554c156499a9266b1c42a6ca4654d2b5b52d25c0b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible9Modes.m2604.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x4a8792a664ad6ea2f646d711c54475912a60500cd423352d2d906e661419b9c66e91aa586aa65c4a872e2a905ea43ba9528a71529c64a9326a918b1422c50bb14aec6f2b334acceab34a91d61652a59a99672a5ab9a6b689cb8ca53a696d1a9bcac06cb31b1295b681d9aa66701d9ca89a846d29594b58591ac72a21467451d31aba2a7346c074 ++
      wordBlock 18 3 0x14a0b73652a6ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible9Modes.m2604.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0x459511d64488d52b59652a19a6466e719ba468275a2706a675aa896aa85ada5712a1c99272e2a9468a51b29528a89c2a6f1b04aec508b1b2acc68b33aacd10b344acd2b46d651d6166a65a1aa6ae69c5ac72e3296d1a73a6ace2b19d1195b470ad1c2d4b58d90ada446e9d134a0752c604b5854c2bab182c0f2519d1474c6ae8a9cd1a83caa11a ++
      wordBlock 18 6 0xa9b294235656b5c0b571235c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible9Modes.m2604.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0xb1bd91816471511d6452d2d95ac661419a6066a619ca868e95a8816aa21aa896aa61aaa16b695c8407264a946ca54a296d6a5c4298d6a71529c64a71b29d28a9326c2f2b1422c52bb1bcacd10465451b59509d194a966a65a99a709d1c5aca53a6a2f2b09d2c46c4656d1c2d4a06d281e4b5914636519d94c2d72a26c4c94607929594b181aa60 ++
      wordBlock 18 15 0x1260e5254ec710b244d4d54a8b8919534ad6d423552d25c48d716b69712a940ea6f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible9Modes.m2604.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0xa93391c54475912a60661419a6466e719ba468675a8586aa65aaa172e2a90eea511a946ea54a296d6a71529c6ca9102a4c9aa462c503b14aec6cab1bcaccd2b33aacd2a475854c6c652a59a996ae69ada272e3294e9a5b469ce9a9bcac6744656d2636499d126764a06d4635518d9c076702b5ca89a81d926354a5652d61519d1474c6ae8a9cd1 ++
      wordBlock 18 5 0x2a50873651403571235c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible9Modes.m2604.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0x471b12b5966141985e669919ba468275a8586a275a99d6aa25aaa1709c1cb8aa5b5a9710a71929c6ca8982a670a9bc6c12bb0bcac670b1b2acd12b34ad1b59475859a996ae69cb8ca5b46a2f2ab38ac674b31b1181d470ad1c2d498d9281b4a0792d63518d94c2d646a99995702b5ca89a446e9d134b5854c2b519d1474c6ae8a9cd1a83caa11a ++
      wordBlock 18 7 0x2c708b1c42c71266a86a6ca702d5c995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible9Modes.m2604.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0x66e719ba468275a0b56a161a8856a275a99d6aa21aa896aa61c4a87264a906ca41ba90eea51a29500a54a2a440a9326c468b140ec508b142ecd13465454b4c652a59a996a669cb8ca53a698d1ab38ac27446075195b470ad1c2d4a06d90ad666499995681d9aa646a999c076a744ea0f6b13252959530ad91acb03c9c074706b2a0f2a846ac074 ++
      wordBlock 18 15 0x12a0e5305549534758d23634ad6dc0b572215c995a44a92a60508cd4b4b652a19a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible9Modes.m2604.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x46d711c50471511d544759122354ad652c25500cd423352d2d906e652a195ac669799a6666e719ba468e95aa896b69690eea51129468a51b29528a89c2ace1b04aec133b1422c6cab33aacd10b344acd2a475859a996ae69ada2716b1cb8ca5b469ce9a9bcac444530b5a074681d9aa66701d9ca89a846d2d61646b1467451d31aba2701d29cd1 ++
      wordBlock 18 12 0xb0ccea6ca480792a1e4a9992b5b508d595ad68671c48d716b6a2f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible9Modes.m2604.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0xa817aa4ce458591d544759127494b095905e656b1a26068e95a89d6a675c992a511a94eea54a296d6a71829c64a9326c12bb1422cceab344acd2b45d4542746426594a968669c274716b294e9a5b46ace2b09d1181d4656d1c2b470b526764b1912d63518d5463651d2591aa66655c0a9702b6911aa446eac64b03d9281dab182c0f2a83caa11a ++
      wordBlock 18 8 0x52055a48853551a3a471235c5ad72215c995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible9Modes.m2604.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0xa8172a4ce45941165646059203548565226049d25403352d2d9a5c669999ba468275a8806a261c8807264a906ca511a946ea5b5a9710a635a9910b04cec2f245d454b4c6426594a968e89a99a72e3294e9a8bcaa6f2b01b2c274498d9281e518d54636519d999926a991aa66702a5c0ada446ea076a846ec0f1b13252635646b190a9701d1c1ac ++
      wordBlock 18 13 0x1260e518559260692369260b2442a6ca4a8792b63702d5c48d716b69712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible9Modes.m2604.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0x91a36912ba8172a05ea89d2a4ce05b581b5c0932425491264a16d68b0962ca59334a905ea41b290eea5b5aa4c9b334acd13b34ac16d10a6682da212d3210a9852a616d1883ca2ce2a43a696d1ab38ac06cb09d015ad0656c199208d8c23640a56c44c9116b61c2b888ce22368a86e2a1e908da42f692b3a911aa744aa074a83c6c0f2a846ac074 ++
      wordBlock 18 9 0x2209d0654c2ba41163449958ab3a2ae6900d6448d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible9Modes.m2604.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0xa817aa27404d901b5c1264a128085b5a22a58b0962ca08b296468891b2a905ea43ba946ca5c4298d6a71829c64a9402c12bb1402c6cab1bcacc68b3440299a88b8aa6f2aa46ac444056b418d208d8c2364116b61cad888ce223688bda2a1b8a87a4235908da4acea446ea074a846c15ac0635823a510bca1ca890bca9d10ab18023a211532c074 ++
      wordBlock 18 10 0x8688e248db1c401363095302b64840ae2ae6a634aa05c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible9Modes.m2604.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0x9526102e85b5a1a9888076228588ac226358aa222a998aa822aa18ab262c259282e9446a53ba9500a54a296d6a64629c64a71b2a270aa462c50bb14aecd1010dd210a985b4690e9a53a698d1b11b015ad0656c236408e90295b116b61c2d908d64a8992b26a076b01dac0f1b132415ac08e94454b92a229d10a83c6ac600634419591153045ac ++
      wordBlock 18 13 0x4795a9422c91306d8424ce0ad8e463591a3646f1a933aa503aa46c1364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible9Modes.m2604.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0x932425490ad644aca840ba201d880d622a088ac226358aa662aa18ab262ca18b2a642b0a417a946ea5c4298d6a64429918a71529c64a71b2a260a89c2a670b19c2c6cab1bcaccd2b344acd2a06d64299a0ae88474c12d3210a986a662acaa53a696d1a73a6a6f2aa46815ad1133845ad908da42f6932a6c0f60635a42f2a83c422f208e8a1cd1 ++
      wordBlock 18 12 0x8585ac91006d841d61b3150458d8807a4035918d6a05eb11b81794⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible9Modes.m2604.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0xb1b3825490a6742b611256e16d6880762a888aa622a998aa822aa18ab862c2590a0242b0a51a298d6a8982a4c9a99c2a918b046ec270b140ec50bb19c2c6cab334acd13b34a814e90a66a1a998b38a94e9a6344199208bd8295b10bd84549870ae1c2d888da2a1b908da4a89932b6911aa744a9d1306358454b90bca4a88b03c818d10656423a2 ++
      wordBlock 18 15 0x24c15aa162a900b2102c91009b2a1ae1aa408199a12656102b900d646cea73aaa133⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible9Modes.m2604.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0xa54ae9712a817aa26605e501d940932425490ad862a888aa662aa18b386448891bca905ea41ba90eea51a29528a64429c54a9326a918b04aec503b142ec6f2b344826f20ae882da212d304dac86a662acaa53a69ce9a9bcac06cb09d0195b0a56e1cd2888ce223688bda2a1b908da4ca9a81d2a0f60a564454b8687a4a8892b2a1ca9a7346c074 ++
      wordBlock 18 10 0x6e921a26b24401b610ae6847941365019530ae92102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible9Modes.m2604.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1632 : BetaIrreducible9Modes.m1632.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span2604 : BetaIrreducible9Modes.m2604.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible9Rows40
