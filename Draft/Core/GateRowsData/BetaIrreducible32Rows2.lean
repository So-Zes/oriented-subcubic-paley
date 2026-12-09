module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible32Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible32Rows2

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x76201d88376649d9937a109e880ad102b501af18abc64b41dad0f6b5102d500b5406dcd4b846ee440b9116e4c9b9336e500cc2b73280cca1b3300ccc1b3366d4a035284d4c03611bd8477615bd8a036284d8c036689d9d29e1aeac3cf515d6c2adb1ab6e20dba63741d6d0f5b5116dd15d8c1b668e6e209e882ad106d0f3b5106dd14d4c136304 ++
      wordBlock 18 49 0x1db59bb6b336f26c1d5e1abac3d6d11ed457b60ab7ad2ebda5d5b59d15db86bb30f3782bab073d4475e1ad7ad32b0f6cdc4b515bd5b475749d82b763647aa2ebc65d5c59bb637807ab02bac6bad485b7656ed14cda2b5035d891b66ce6c2b9b1ad6e101b8426e201bba1741cdd843⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible32Modes.m1136.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x14c1054411521463048ce9a3a618ed8e5acb976566caacc0af5035d59c433640cd9833a40d6a452f61634859931932464cd1a56e32808f2b6523494a02528494bda5cd297352628098a126a899ab333280cca1b3306d4a035284d5c47611bd84776280d8a136300d9d2863a6d457652309735662869ab2f6286d8c1b674e195375304d8c13668a ++
      wordBlock 18 45 0x33035cd8cb36720d4163c65d457b3033cd9c438428f6965a190e10c38831541463068c8c23a638ee8e3d650e40854811a40869928ed863da29686e6cadcdc4b511bd456f56d1d9c4833600ce8059901932065488f0b252869aa2f3360d4a1b57160e2083903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible32Modes.m1136.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x5765566cecda2b5035d43cf5671d891b66ce2d0a4b42d2d400b5012d6b4bba12ee90d501358c4d79135e48e5003a86cea1c4f0a93c624f1913d6256101584359d29681a5a1016842cc2b730aecca033300ccc1b3366d4a035284d4c035711d84776284d9a27674a57597515d2d0a0bba33541538434f595674e5a06330abccc136286d8c18eb1c ++
      wordBlock 18 43 0x136f12d214b6323aa30eacc4d8c96c2cd5b5b30f3390a0e68e3ab2d5796560615cd535204dba4390b4eb4c4d9d9595b576533689d446f515bd4d9356d1d82b762442d414d7164f1956843ccd835286d5c58bb6335214db1c39534e68a4d9c53903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible32Modes.m1136.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x92bce4b63936889636268709ba4290b4a500296b4a6312a864ab192ae84c500316a0c63231e48cb1b459d91840465611c2c4759127494b0b5467251d29481b52101495b530aa123684bda1cac87352228088bc22a198ab262cad9286e4c2a93348a71129e44cba345d394d6286b322cd5250a0979626c711818499c528184b596223092b2e4caa ++
      wordBlock 18 32 0x2953548d384e98a505296a548435256a128684bd0948825eb89b4c310c0c68a32b2ccb6345b391796460a11d144753126d14a4412d5d520c21218888622a618ab462d658b6564260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible32Modes.m1244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0xa7472a461a91c6c0cbb10a11636459d91958470b11c6447591263149d2528404a5612c2d4b195463251d29481b530a990ae661019880669919ba4681d5a1ad6aa25c073702adc99272a2e9076a43da911ea51029500a7352a075a83d6a11db046ec4c8b3449174e531894d626a641c88272e8e94c8a9106acd5ab4551818499c591ae6a986c0f3 ++
      wordBlock 18 38 0x52349490072c6eacad6a905ab91a741116d6662a1a01d68695ab596ad85c02bb12a2cdaa52109c8427210ea501a941516ce45e591d1449b4528304b5752d95520c19196660619b1c66d31a15d6a44291aea50a29488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible32Modes.m1244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x9368a90cea46ba9428a52229d1ca91c6c0cbb1182ccaab368813a4056a018d00656022f008d802549096b444c81152045a812348495b1264a1a1c870b21cac8735222808a8662a898b2b642f09286e4c2a9334a9076a43da9440a81d6a0f5a8476ac65b01cec11b0532043a0848c21acc8b35694c8a9106acd5ab456cc62888c24caaa7452c0f3 ++
      wordBlock 18 45 0x490384b529da4a9226a4adb06ac13041220a4c829358a9d04b018c44a8126aa1b5c876521dac8abc62b598ad864a33a407a902ea435aa01dab696c02b04d9824c884a12128684bc212f4a94041396095744260123ce22188a9862ad18b6564af392d8e4c8a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible32Modes.m1244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0xa5222c0cbb10a2ccaab368b1314c4c732165c8c432671c9b4740f3d08c3426066101988066991a075682b5a1ad6ae85c1ab72649ca8ba41da90f6a447a9440a54029c64a7352a075a83d6a11db046ec4c8b1402cd12c447b115ec84772280c8d832689c9d2740abd046f415b6a641c8827298e94c8a9106ad15c4c13168ed0d8191aeb03cf215d ++
      wordBlock 18 33 0x1ca1ba7692ac2dc58db2631d18cb46d26a9069d04d1a09a1a56ad65cb4bab696c02bb36ab16d6c9d87414bd1bc9c993a9336a505c4a1b136664659981866d31a1956a061c8aa72d8e91ae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible32Modes.m1244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x84a1a12f0c4a1013ae0957425651098048cb123ce2a618b65642289322a4da2c88c32671c9b474260d1aa812f6056a019580664022f008e8045a81234a123684a021a1c87352228088bc22a198aa262c2d8b2b64a1b930aa4cd2c4d931716c82b7211dc8a032749d046f415bd1c4b474a053201548095361acc8b3571304c5a3b174ec9c464caa ++
      wordBlock 18 35 0x14f086a1024f51240c491a876934073d18c81304091064a6392b4e4c629320b4682d1d881918096942918876b22da5909c24a33c407b102ec80d726f1d00cf414bd1bc81366096a025a9125684993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible32Modes.m1244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0xc4a18948825eb89b4c29b44c68a31e88cacb4998526d14b5752d95520a3131cc5b3b2165c99c726d1d03cf4163d098346aa258d8971626870a42d2a864aba131400c5a8318c8c7923286ccb1b459d919584719126314a1012c2d51d29481bc447b115ec4c0320adc9a27411bd1c48cba345d3b168e25e589b1c310a11818499c528184b597215d ++
      wordBlock 18 25 0x14cd2c8bc09a8c26c10c4184a6412cd55234f2115d1a08a5a5312211d94476b146ca51bc9482b536ab2270c8c63403329404a505521094843⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible32Modes.m1244.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x8ce9a3a618ed665af39b208b4292d6a4b7122de48d501358c4d71136c6cdba439414e71239e48ea1c3ae9137494e1093c624f589563155d2558435656d5c645759168425a56a32868cbda3a898eb263c2a8f34a528494bd262849aa326cd22de58ba192ec64d429356a4e6324d9c5381a570b16632599ca3a1996b2e5c2c988d0eb1c559c63caa ++
      wordBlock 18 54 0x2d8a8b6892dbd8eb644d8a936ce55b256c1c5b4496dad8f64a5a31969925b5b96d926c1c9b5926d9536b2d37969b594bb6139234e6ca55b4559035644d5d9459b2969028c91a3b61949125d949ad726cca4d8c56c65968725a8b9b0aa6cd52deb8db14390d4e54d39bc93661560ad58d3576b16d4d5b576321e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible32Modes.m1244.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 18 60 0xbb47136364dd2538424f0a93d62558c557495606d595b571915d645a06968425b0b56d646c1d9b0ae6e109ba896ee85d8437620dd99376991da8976e91e0ad786b5e9927a991ea8c7ae92b076ac3dab4c9af18abcd2b41ced11bb5406e11db9416ecd2bb4493671598c96672742add1abac47ae075b83d556716c6b9b8826e985e882b5106dd14 ++
      wordBlock 18 49 0x2b419ac6996c1c5b649db937a44ab0ceb96b53796ad1c556d15644dd0337644dea447ad31eb5caf6aadc44b8076eccabb40936315b1896c654d985391a5634d5d14576b16d4d6c079b1a66e2a9ba416ed65da41780d5e15d7a229ea747ac72b461b40aed0d3b51c6d4a9b7412ddac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible32Modes.m1244.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0xb76b2e035bb47032f60d32435490e34853641532455491656c599318e9065ad1a64a32368ca1a3a898eb263c2a8f34a528494bd25a1b96a2662849a8726accac1dab0f6ad406bc62af34abd12b41ced4c9b7192dcd4b8476e445b9416ec64bb44a3a1996b2e5c2c972b2623498bd26caaac47ae075b83d433a61634c654d8f2aad0f3b5106dd14 ++
      wordBlock 18 50 0x161ced0638eb465b6396e925d649b592b0aead226eda40ce5a6d650d58459031921468ca1a40a3246968ce6244b8076e48dbb32a5a8b96a326c2abb35433ae0d104530414eb05441152a458f3189d0655d1a20868f28ce9a3a618ed666c8aac07ab1aead186d02bb434ed471b52a6dd04⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible32Modes.m1244.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1136 : BetaIrreducible32Modes.m1136.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span1244 : BetaIrreducible32Modes.m1244.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11)))))


end Seven.GateBits.BetaIrreducible32Rows2
