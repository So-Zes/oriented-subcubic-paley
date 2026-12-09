module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows6

def input0 : Chunk := ⟨25,
      wordBlock 18 60 0x51d2547725206d4843640b9915e656a19840661419898668719a9c66d719b9c66e91a07368275a19d6a201a8986a661aa636a991ab616ae65aba46b695c033701d9c0ad71221c4a872101c99072d2e902ea417a906ea510294a8a56a29cd2a73b29d94a8176a270a9102a6f1ab696c270b1102c488b12a2c4c9b1bc91c2c4b1959990a81d6c073 ++
      wordBlock 18 51 0x11cea4b392a58d473491daa488d123644a86d2a1c4ad7146c951bc547715204d4a0b531b592666aa31c85372d6dcb89a499a9656a5b4aa19da9216a488b1236c4adb1bc6cd92440b9161645959167645d591990468711b5c470512260499d926f14a56d2b594ad852d64500cd463651b2946f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨26,
      wordBlock 18 60 0x640b994a8656a19840661419858662619a5c669919a9c66e919dac68475a19d689c1a8406a161a9986a865aa646aa65aba36ae91ada5700cdc270716a1c9927264dca8972e2e90aea43ba911ba44769468a52a296d6a8076a05da846ea270a9102a445a9336a505ab396c075b03d6c133b09c2c440b1222c4c94b1954632530a99990706aea11d ++
      wordBlock 18 49 0x11c2251845a58d7111529984b39546f15244d49935282d4c6d6498193a069115aa8c716b5c8507244e9260a5c4a9daaa9236a50dab3b6c2f6b1416c903b244d1616458d916d6461411990470a91c2d471511c6c4765126f14a10128584a8652c254b6954033509c1460a518c5481b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨27,
      wordBlock 18 60 0x4b0b52c644b591402b500cd4631518d946ca5206d4b4b64079902e642799840661419858664619a6466d71a01d680d5a07368275a2706a101a9186a865aa636a991c02b700cdc06b709c1c84272a25cb4ba40ba905ea42ba9440a53a29528a5b5a9716a734aa01da847aa270a8bc2a440a9336a500aa462c0f5b09c2c440b13354672b01cec4c8 ++
      wordBlock 18 59 0x11c62471a92a1c4a98d2ce551b2546f15250d49536499994686610d985366d91a15e68999a48d6a871ab5c6ad8dab64711a1c8527214dc90272441ca1b72d6e9c62a9236a508b1226c48db12b6c6f1b1c2ac8d0b240ac910440b9161645b59171645d59191046461195b46d711c14471911c6c47591203548981227049bc528404a4612a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨42,
      wordBlock 18 60 0xb240ec913b364812f6056b416d606648199308d9024cd096b4295b1132444cd116b4495b126484b4b8407a102e848da128685b5a1c14870aa1cad883d62a1c8aa662aa18ab262ca58b2b62ce5900ce4a8992d2e4cada407a902ea41ba90eea71929cd5a744aa01da80d6a076a84d6a4cdab192ace5ab696c02bb00cec06bb1326c4cda8476c073 ++
      wordBlock 18 60 0xb204c250d1214e41730499819120644c191a0646c1daa08990237408dd824ed0941425850ad702b640ae8c4376113a444ed11bc449021244c491b1260a122684a9a136686d9220ad89226248d8a98e2a648ad722b64902b640ae903d64489912a6468e91bc64b8b933569712a764aa274a89daa489a9236a4c1ab296c06eb09dac429b1226c4a9 ++
      wordBlock 18 1 0x29c22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨43,
      wordBlock 18 60 0x1256c499012d2e101e840ba128485b5a1b5c8734a2234888da22a088bda23a08a8722ca58b2b62da5900ce423690a0242b09282e4b4b932b64cd2a407a902ea41ba90eea54a296d6a5c5a98d0a71529c64a7652a05da83daa270a9322a500aa462c02bb00cec06bb09c2ccd2056a018d00664023a010bc044c8116a222f090bc2ac65b01cec4c8 ++
      wordBlock 18 39 0x1ba409614258d0ad702ba41240849121246a12a084d9a1aa486d9220ad88d9a248d8ad722b64902b64b5ba718aa508b2342c900b2440136604e8014e8089c022f608d9824c80a460295b109c044e81162045ad1234048d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨44,
      wordBlock 18 60 0x126404b4b840ba10ae848da128484a1a12f6852a216d6873561d94880762035883d622a088d8223a08aa862ac98ad662c258b2962cad8b39640ab908da427092b264b4b932b6901ea40ba90aea43da911ba51029528a5b5a9c64a7356a01da8176a270a9406a918ab396c075b03d6c270b1222c4c9056a0199008d8023a0116a21caca83d6ac65 ++
      wordBlock 18 48 0xb214024ed0961429000a6002b190ae9044e9113b449131246e136084e8215a8892362a9c90dc2463191bc64b5ba49829850a9422a840aa162c0b3b0cc2c840b244eccd5b33b4136004e8016d606440195b089c024cd0952025490a4602b59109c044881132444cd1162045ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨45,
      wordBlock 18 60 0x1152445a911b28474a1234048d21256849928407a102e842ba123684a1a1c2d872b61cd287652201d880d6226088bda26318a8862a998ab262c258b2b6427091b2a4a8992b264cada40ba905ea41ba90aea43ba9440a54029528a734a9d94a76b2a01da80d6a076a89c2a918ab396c0f5b09c2c440b36a818d010bc044c888bc242f0a7352c4c8 ++
      wordBlock 18 60 0x11e461d6292e2424ad0ad702b990ae9044ed12408491012468499a8427a12e685bda1b64873aa20ad892362acc8ad722b648ae9240ad903d6428690b02463191d2a9840a70b69c62a9236a840aa162c035b1226c840b2342c910b30b414e806440199206d701dac08980227008d9023a40932424cd0952425a90a4602b590ae8442701133444e8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨46,
      wordBlock 18 60 0x12d2e1280852a216d68686e1c2a8734a201d880d6226088a8222e088bda23608a86e2b618b0962c2d8b6964033902ae428090ac2463292d2e905ea41ba9076a510294a8a5b5a9716a63429918a734a9d12a8076a035a81daa260a89c2a918ab696c02bb00cec0abb04cec270b31aaccd2b33a822f008d80295810bc044c888bc242f092a2ec4c8 ++
      wordBlock 18 57 0x12660644c191b0666c250509614258d0ac642ba31240c491b1260c499b1364a10ab8499a12a084d822370892062488892264b5b92e2e9266a61029c62a80cea488a9436a840aa162c50db2102c8d0b244c1360052a014e80644019920664c226008b8022f6093202549096b42918109c044a8113a045ad11b2848d0126484993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 17 25 :=
  ((((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows6
