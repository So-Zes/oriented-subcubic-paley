module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible21Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible21Rows15

def input0 : Chunk := ⟨345,
      wordBlock 18 59 0x330ee4f14b56c92d8a8da3336c0ce40d39074e51d39b28eacc3ae313daa55dc5599357351694acc91b3266d444f52f4d5b4756f1d8d7366cad9c28bb99576b36135d8dd367322d8c8b7162de48da1b36e90e42d39c48e7923ae9136324d9d9374a55d255d645b593374ad9c4938424f0a93c625a0696842d8474d5a94e069395a598cb311e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible21Modes.m1252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨346,
      wordBlock 18 56 0x5a028e5a54f648e58539634ea0c4f6a958735664d5c14571516c44cc99b3766d42cf5113d49d356b1d5cc75751d5dc76344352a4e7323a8d15c6cd40af512bd89d0b6362de48da1c36e8ce5ad39e4936364dd395749571915d645b1916d64cda273712d5a2763642d404e5053a8713c2a5610d681ad8474bb19cc57b50ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible21Modes.m1252.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨347,
      wordBlock 18 60 0x36e313d9235b44eacc3ae313daa5604d58535654d5cd45a509694a5b073302ecc91b3266d49d352b4d5b47608dd8277635cd9b28bb9939bc8ea34571b166f2cc07b502bd4ab36075d82d76274d8bd36374d9dc8b6362de48da1c36e90e7923ae91374e55d25581b571915d645b1956d64cdd3b515bd82b4ea1c5610d695ad4a136284356a5395a ++
      wordBlock 18 2 0xd414f506b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible21Modes.m1252.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨348,
      wordBlock 18 60 0xccb98bac94f64956c95b65736ced499356c9d8a90b4812e884d48136c0ce40d39474e70a3ae313c224f6893daa5604d5c54cdc0b5113d44cf56d1d5bc7601dd9c08d4a939cc9391a558a5582b576b3309ed4ab36035d83d762742dc48b79236e90e5ad39e48eba4571916c65cda3b5689d9c48b429358c4e5054f0a95631cc2bb611d2e865381a ++
      wordBlock 18 2 0x5a0296c5d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible21Modes.m1252.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨349,
      wordBlock 18 60 0x5a32b51535652f31162e884da3439334ea0c3ad3156d15650d5953571115c54575516d5ccc4bb3266d5b4756f1d82776344d9b28d4a939bc8ea344e1695c6cd82d760f5d89d36374d99c8b6362dc58e7124d8d9374e5606d595b571916c2d5b1916d64cda3b5364d5a2760add8d9367122d0a4d6313a87138425610d6842cc2bb3306570b3311e ++
      wordBlock 18 3 0xb72e2ea853ce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible21Modes.m1252.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x316b4c63231cc8c7aa328cccb0b44079102e45859162e45959181b46141185846561195b46d711c2c470b51c54471b11d54480752035489812636499d927614a16128704a561402b509c14636519c9474a520ad494b530aa101e840ba12a884b5a14a8868721cac872b61cd288076203588a8222b088bc222f68aa862ca5900ae448891bca4a8b ++
      wordBlock 18 33 0x11950509d94d4a888d222e0902b640f6912a644ad91320901e256b4971626440991826e509dac28074a03529074a51829694a6362a460aa1b2ac64aba12ae90c02b300ccc508314a0c5a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible21Modes.m2305.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x500ad4270518d9467251d25474a520ad48335252d4b4b530a9905e642b994a86616198a8666499a5c66e519b9c676b1a075682d5a1a568981a8986a991aa996aa85aba16ae91ada5701cdc0ab709c1c488712a1c8a872a25ca8ba41ba911ba51a29518a54a296d6a64429c54a744aa075a846ea260a9bc6c0f6b1326c528b1b2ac6f2b33aacd2a ++
      wordBlock 18 29 0x14b736666aa4f0a93d6a51dab396c276b0cc2c4cdb1ccacd0a45859162e45959181b4656d1c2c470b51d5448981263649d8528704a5612b594ad852c1d4b0952c64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible21Modes.m2305.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x1232848f21252c49aa12d2e101e840ba122e84aa212d6852a216d68686e1a1c870b21cd287352201d880d6223688a8222f08a86e2a998aa862ae18b0762c258b296402b900ce4236912224a0b928ce4a8b932b6905ea41ba90d6a446e9468a71529c6ca734a9cd4a744aa076a83d6a11ba8982a6f1aa462ac65b04aec133b09c2c4c8b14a2cd2a ++
      wordBlock 18 28 0xad92162ea84d6a530ab396c10bb23281394056b416d6065601990066481b5c08d8023640969426f10a56c2b590ad8442f010bd844c91152045a8116b446ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible21Modes.m2305.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0x68275a1a5689c1a8586a1c1a8986a991aaa16ae85aba46b695c076702adc1ab712a1c87072221c8a872a25cdaaa417a90eea446e911ea54629528a5b5a9910a71b29cd2a7352a075a83d6a460a9bc6ac64b01cec12bb09c2c4c8b14a2c6cab33ab10adc446f12a8c4c431318c5c4b1b5cc846f22b0c8d932761ca4632b59cad874133d052f4b4b ++
      wordBlock 18 44 0x716b5cb8ba89daa2f6a9476a530aa46eace5b0bdac4cdb13a6cd0ac4abb1316c4d53135ec644f195bc84d72366c8dd32561ca263291bca56f2b64d02d74328d123746a9d1d3b4772d22a3494bd2d25906e642b994a86616198a8666499b9c676b1a076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible21Modes.m2305.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 60 0xa56c2b610b69442f6113244548116a045ad1232849aa12d2c4daa840ba122e84b5a14a885b5a1a1b868721c2c8734a1cd4880762035888da22a089bc62a198a86e2a998aa862ae18b0762c258b2964033908da42f09122244a891bca4a3392a2f10aec447b115bc4aa31310c52a31712c8277211bc8ac32330ca463412bd1a274732d1d2b4b4b ++
      wordBlock 18 36 0x95602ba4113362a238b276463291b3a4c8dc4d7b1528c5d5b191bc84d72366c946326a1ca2632b64d1a3b4772d22234b0b04e5015ad05b5818d2066401b5c076b022f008bd8236008d9023a00969426f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible21Modes.m2305.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨10,
      wordBlock 18 60 0x316a0c5ad318c8c63631c28ca0b328cccb0b336a9101e440b91616458b916564606d18504616119584656d1b5c470b51c54480752035498d926764a06d28704ad852c64509c1474951d29482b520cd494b52d2f10adc42bb111bc447b115bc457b12a8c4c6314a8c5c5b209dc82d7211dc856f22b0c8d932761c9dc72918d02af4133d052f4732 ++
      wordBlock 18 32 0x459b91950531a94d4ac646b2366caa872b64d152346a9256b4971625e489910264609b9c280d4a41d290d4a5a5298d8aa192a86cab192ac6caba12ae90ada5300acc42d31420c528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible21Modes.m2305.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨14,
      wordBlock 18 60 0x39400e50539634e70a39e28e9023a468ea1b3a870eb1b3ae3132664d8b936464d99937614e1013c2d4f1893d624f5915033549115274558c5567655d455813560cd58435650d595357151601d58911674959d29681b5a101695a5a56d6d5c8c0ba32268ca0232868cb9a34a98eb863cad8f3aa528094bda548197352601d98a02648d9aa266cca ++
      wordBlock 18 18 0x94bc2608d9aa70b5ad2dea8b9022ee84bdaa35404d63635c44d7123644cda3336c0cdb1336e50e41d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible21Modes.m2305.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨15,
      wordBlock 18 60 0x558d9567655d4557715604d58335610d5953571115c5457551601d58911674a5a06d68405a109695b5ad316b5c5b075b1ad6c919b2666d205b4a96e201b9aa6ea85bba1741d9d24475205d84076201d9927664ddb9478235e09d78675e48d7a101e99a7a971eb9cac19ab0eeac91ab266ad102b4c1ad402bceab43dad113b49d2d440b5306e6ca ++
      wordBlock 18 19 0x1dab17aa2eb505b5b5ad711b8176e300b9322e50dbb172eccdbb429362e4ed853c2a4f0b53d62549d15631⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible21Modes.m2305.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x1654c599317650634418e1064c919334654919614658d19b2868c21a56c69821ad306b5c8c0ba32268cb9a34a98ea063aa18eb863c2a8f0b63cad8f3aa5033948d2528094bd252f696a065ad197352601d98a02648d9a86e6a1c9aa266c8dac19ab0eeac91ab266ad102b4e9ad406bc64af38abceab41ced0f6b444ed274b5102d903b846ee902 ++
      wordBlock 18 24 0x94bc2608d9b036b505ad99abc65b8176e702b9c2aeccd0cb9833660d6b439820e6a83b6114d10537414e50554115b4456f1163485943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible21Modes.m2305.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1252 : BetaIrreducible21Modes.m1252.Ranked models[3]! BetaPrefixes.p331 131 136 :=
  (((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))))

theorem span2305 : BetaIrreducible21Modes.m2305.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input13 (by decide +kernel) h13)))))


end Seven.GateBits.BetaIrreducible21Rows15
