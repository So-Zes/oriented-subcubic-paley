module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows2

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x79235e8407a109e8807a609e9927a669ea8c7ae31eb9cac1bab0eeac3dab266ad102b4c1ad3a6b501af18abc64af38ad073b49d2d440b5326d501b5b46d903b644edcd2b7352dd12b9336e500b9416e6caba40b3280cca1b3366cd20734a9cdc4b3749ced87511bd44cf515bd45cf5284d4d135374d5c475712d640f609dd846f6364d9217674a ++
      wordBlock 18 45 0x1b445ac1d6d11eccadb511ed82af68836f695da5c79635eda5acb9ad6d6ba40eeceabb4ab3346cd21736b1cddc75286d4c1b5716d654f595bdad2db0ae6c919b2666d205b4a96e649bba1741d9d24476101d8437664dda8976e91dd9478275e0ad78675e1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m2521.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x18e9064c91933465851963465ad19b2868c21a56c69821a648699a1ad32302e8c89a32808cb9a32f68d2a63aa18eb863c2a8f34a3ce28f3aa503394a1252f49520656f19686e5a899807662809923666ca9a86e6a1c9aa326ac99b0b66cadcc2b73286ccc1b3364ccd9b3712ce40b511bd44cf515bd4c035481d5c475771d644f60add9c2b674a ++
      wordBlock 18 50 0x96a6f5756d82ac3ba116d705d541b6546daa8dbc636f68f0963ca594b1252c695b5a5a8c980b73346cd2173500cdac73771d42cf5286d4c1b5716d6d736505da40f6b4b0cbd833660d30434e90d50435ad0e30839820ed843daa14bd8534414dd0538415524599317650634418d906384⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m2521.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x39c28e71239e28e7923a408e91a3a86cea1c3ae30eb9c3ae91302e4c99936364dd2538404e1093b614f1893c64540cd5631558d9567655d4558135654d595b571515d5457591674a5a06d68405a109695a5a56d6b4c5b0b730adcca1b3300ccd9b3481cda273712ced87511bd44cf515bd45cf5284d52075711d5c4b5903d827760add8a136364 ++
      wordBlock 18 52 0x4c1d731352dcc4d01ecc2d73736d447b5756d84af6a8b2d414b5852f694e9823a82cea0c3b6a8edad4c1d95b5c5a10d6b4bcc4bb3346cd2033485cddc73a89cea8750b3d4a1b5306d5c5b5b5cda40f6b4b2d404b6362de48bba12f688d50035e44d9133686cdb1b36e90dd94390b4e50039634e5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m2521.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x2ae90c48831420c528316a0c5ad31bc8c70a31c48c7923282ccb1b4585916364595916764616119104656d1c2d471911d64498d9267649d2528404a46129584a56d2c254b0b52c644b1952d64518d9474951d29481b84a021a1b86d721c2c872b21cad8734a22368898222a088bda2a198aa262b598b0b6423690bc242f69286e4a8992b264c2d ++
      wordBlock 18 58 0x253a129985214e12a68aa72437025b48a48829420a58d29cc4aa1c2ad70ab9c31620c63131bc4cb8b45d591950466411c2a476a92da44b6b547715204d4850524414953536b612268498212e686d6e1cea8899a22e088d822a1c8ad722ce58b5924b4992d6c94a8256a095ad2585896d625c48971625e489b1b26e709ba429bc4aba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m1063.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x518c9463651d25474a5256d4c2a640b9905e641b99076642b99850662619990666499b5c66e91a01d680d5a075681d9a19d6a101a8586a261aaa16ad65aba16ae91c033701cdc076702adc1ab706b5ca8972d2e901ea40ba90eea446e9440a51a29528a71929cd2a7352a075a81daa11dab192ac65b00cec11bb04cec4c8b1326c508b14a2ccd2 ++
      wordBlock 18 43 0x11c2247589cb89a718aa40d45d591950470a91daa518c546f15204d485052441491372441c9907264e9daaa8676a488a9236a4c8a9422ace5ab692c48db1335165645b59181b464411918470b51d644765126364a06d29184a5612c254b5912da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m1063.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x116b4495b1264a12f6870b61cac872b61cd2873521d94888da22a088ac222f68a86e2a898aa862ac98ad862c258b0b62ca58b2b62da5908da42709282e4a8992b264cada40ba905ea41ba9076a446e9440a51a294a8a54a29c54a71929cd4a744a9d94a8076a076a83d6a11da9326ac64ab696c073b046ec133b1102c4a8b1322c4c9b1422ccd2 ++
      wordBlock 18 49 0x48538ae724b8b0499813660a6604370116a449531264049931266a126684a1a12e68764a1daa88bd22a1c8ad722da4a73aaa48da9322c06eb13341364052a015a8056b418d006440195b06640199208980227008d80236408e9025ad0a46029580a56c427010bc044881152445a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m1063.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0x6aa85ab596ad85aba4700adc033702b5c1ab72649ca8972a2dcb4ba407a902ea41ba90eea446e9468a54029528a71529cd2a744a9d94a8076a076a83d6a440a9326ada5b00cec073b01dac0f6b046ec133b11a2c4c8b1326c508b14a3101ec40bb111ec457b1364c5b5b201dc80d7209dc82d7211bc84772280c8d832364d00cf40add0ac34749 ++
      wordBlock 18 37 0x1ab9c72141c9107244dc99072d25cb8ba76aaa488a9236a4c8a9422ada4c49831266c4a831360c5b4b46c9d1dc5906e641d990ae66141988066641999266d71a01d680d5a09d68675a1ad6a161a8986a991aa99⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m1063.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x1132445481152445ad12348495b1264a123684bda1a1b868721b5c870b61cac8734a1cd4876521dac888da22a088ac222f68a8662a1b8aa862b618b0962ca58b2b64236909c242809282e4a1b92a264a8b92b264b4b9334b101ec40bb10adc42bb111ec456f1280c5b5b1712c80772035c8277211dc8a032360c8d93402bd04cf4173d09c34749 ++
      wordBlock 18 44 0x8ae7014e80963429981244c495312640499384a821c2a8764a1daa8a8722b5c8b3971266c4d831366c595b2133c8993424004e9014a8056a015ad06348191006460195b0664019920898022f608d9023a40932425490a4602958109c042f010bd844c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m1063.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2521 : BetaIrreducible20Modes.m2521.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span1063 : BetaIrreducible20Modes.m1063.Ranked models[3]! BetaPrefixes.p33 0 5 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows2
