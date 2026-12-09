module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows2

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x14bd8536414e50554915b4456f116348595b1664c5d9418e9064cd1952465ad19b2868ca1a6486b4c8c0ba32368ca1a32f68ea063c2a8f0b63cad8f34a5033948d2528094a1256d19686e5ac997352601d98a1266ca9a8726a899aa326c1d9b2166cadac19ab4c9ad406bc62af44ad11bb5406d903b7192e11bb9116e4c9b9336e505b9b2ae902 ++
      wordBlock 18 47 0x36f10dd845b5c1a6a86daa8da0636f18dbda3af18f216528694b5a5a8c980b66a8bad3c6b505ad99ab676adbdab702ae402bc65b435ad246b59dad6d6b5bcad711b5c4ad843b9322e702ba102e903bb336ecd50cbd833660ce9035490d58435a90d6b438d20e6a83b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m2539.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x741d9d8407610dd88376649d99376911da6476e91dd9478235e1ad78911e4857a101e8427a912b066ac3dab246ac99ab440ad406b902af34ad073b43dad11bb4912d274b5326d501b5b46d913b744ae11bb9326e4cdb9416e6cabb32aed02bb46b30adcca033286ccc1b3364cda073689cdc4b3b61d444f515bd4a135681d640f6364d9217648d ++
      wordBlock 18 43 0x1b1a56d215e5ad7a20de9aa7aa2dedacacbdab4f1ad416b6f1af196d0d6b491ad470b5bcaec45bb33732a8cd5873766d4c1b5310d4d735716d6443595bd6c4f5b4cd6d73614bda40f695bdac6f6b596c1d9b1ad6c999b4a96e649ba816ee91bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m2539.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x17650635c18e9064c91933465ad19b2868ca1a348695a1ad306b5c8c8da34a98ea063ac98f0aa3cd2948d2528094bd2548195b465a1b968ce5ad19734a5cd498076628098a12648599b2a6a1b9aa266a8c9b0766c2d9b2166ccacca1b3306ccd9334a9cda073702cdd273761ce40b511bd4a035284d5a275903d8d936485d9a276702d9c4b691a ++
      wordBlock 18 52 0x9707034f10dbc45b5c1b6aa30f68d21636f18dbda3af194a1a52d694bc256d695bda5a8396a125c84980b66a8b9b3533166ccd833485cd2a33561cdd2b3766ce203514bd4c1b5500d5c5b5b13d6d73614bd92236505da40f6b4b0cbd833660d58435ad0e3483b610f68852f614e5055491656c5993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m2539.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x36c0cdb1336c6cdb9436e90e41d390b4e50039414e5ad39c08e9023a870eba44c0b932664d91936664e10138424f0b53c62549115274558c55636559d957495606d58405610d595b57111601d59d25674a5a06968425a569695b5b07730adcca033286ccc1b3364ccd9b3481cda273b61d446f515bd4a135689d823760add84776284d9d2b6b4c ++
      wordBlock 18 57 0xb1a54c0d7511ed5a18b5052d694b91236448e9033ac0cedaa3b6b530664c8d93c6556d715b6457571602d5a10d694b5ad256b4b5b0b33561cdc1b3766cea075306d4d735549d5c5b5b13d6d87614bd95276903daa336b4bdad64b5002d404b6362de48b7aa2e408bba12ee90d03335400d63635c44d79135e48d9133686cda33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m2539.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x2ac64ab1b2ad64aba4310b4c48831400c632318d8c6ca31c48c7aa32c6ccb4b458b9181b4610119104646119584656d1c2c470b51dac499d927494a10128704a5612c1d4b1912d644b6954632518d9467651d25474a5210148705252d495b8487a12a884b5a12f6870b21cac8734a1cd48898222f68a8662c1d90aa242f0928ce4a8992b264b4b ++
      wordBlock 18 60 0x52341499084d8213a029220a48d29474ab6431320c5a9318c4c6f132c4d1666466411c2a474491daa4b57146f15210d48735240d49105244d494a5344a12468498212ae86d921c2a873561d5c88bd223608a8722b5c8b2162c8d908ba4af193234942d256a0962e25b58971225e489ba429074a43529400a51829694a5ad298d8a6f12a864aa1b ++
      wordBlock 18 2 0x29320a548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m1081.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x4a4612c1d4b0b52d644b6954636519c946ca51d25474a520cd48405256d4c2d536a9901e640b99076646b598a8664619990666499b5c680d5a075682b5a1a56a1c1aa646aa25aba16ae91c02b700cdc07372101ca8972a2dcb4ba407a902ea43da911ea52a29500a71929cd2a744aa075a83d6a11ba8476a4c9a9402ac64b00aec033b1322c4c9 ++
      wordBlock 18 50 0x51e451c62475892c1c52341cb9347449463151b25491064199991268199ab5c6ad8daba3701d5c91072641c993a419a9460a56a29daaa847aa1a5a9222a48da9322a4cda9476ada4b044ec48db12a6ccadb3409162e458d916d6461011910470b51d5c475911dac498c526364a06d2870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m1081.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x10bc042f6112a044c81152045ad1232848f21252c495b1264a122e848da128084b5a1a1b870b21cd2873521d94888da227088a022a198a86e2a898abc62c1d8b2b62da5909c242a89286e4a3392a264a8b92b264b4b930b64cada40ba9076a435a90f6a446e9c64a734a9d12a81daa11ba8476a460a9326a500ab192ac65b01cec076b11c2c4c9 ++
      wordBlock 18 54 0x928c4126604d8013a009334254812440495a126404993126a21260873561d928a8722b5c8ae922c8d8b5924af19323690aea51829daaa9222a4c8a9336ada4ab6b6c075b02aec113b12b6c4cd04e9014a8056a015ad06440195b06640199208980227008bd82364093c425490958425a5096b429180a560295b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m1081.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x682b5a9186a991ab596ad85aba4700adc033701cdc0ad706b5c840721c1c88072649ca8972a2dcb4ba40ba90f6a446e911ea51029c64a734a9cd4a744a9daca8076a460a9326a500ab192ac65ab696c02bb00cec076b046ec4c8b1403102ec456f1280c4aa31300c4c631364c5b5b1712c5c5b201dc82b7215bc8d8326f1c9d274033d1a274749 ++
      wordBlock 18 45 0x1ca31ab073162a64199a8886a561ab5c72441c990a518295a8a76aaa488a9322a4cdab0b6adadb044ec5a8c49831360c4d9b1636c5bdb208dc89d322f0c98db2676d0bc34310d18cb4676d1bc746f6d1c09902e641d9988066641999266d719ba468075a075⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m1081.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2539 : BetaIrreducible18Modes.m2539.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span1081 : BetaIrreducible18Modes.m1081.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)))


end Seven.GateBits.BetaIrreducible18Rows2
