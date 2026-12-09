module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows12

def input0 : Chunk := ⟨142,
      wordBlock 18 54 0x33440c833d0524902e26440a918440b91840471811d6449d252a60509c14749521014b4b530b71364c9a3740add1d24c510461814c35c6aa32085c8a34962e26c40a51829694c433328cd162e4a1c1482b520cd48705252f12a8c4c432161250b8ab18310ad26354b180951029875161e4987528604b0d74288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m2568.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨143,
      wordBlock 18 60 0x53527408dd0527431026460a9182ae90c63631c40cb1a336a9102e46119201d4ad652d64518d54749521031300c9a372918cad8740a9d02b74302d1a37471226ea91860461991c744a1992c74c82072085c8a20941e29074a43529694a7a531ea9162e460b92870521c312a8d0aa0942e25c40a635519c3468826eb1161e49877175cc9c634288 ++
      wordBlock 18 10 0x2668897a226e889d92324414b49d15274b4926e491666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m2568.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨144,
      wordBlock 18 54 0x246a91a60c92211666c4448ada5300cd2a6052103115bc52a320adc856f2688d2d2c9513268aca61e2a694c5103144d1866c82172288d040ca518328cd162e460b926604a0d5482b520cd494b5352f12a8c4c4342a825c409b182ac60c42b499c14670c5c43468825440961e29c6128604a5852c35530cf4288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m2568.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨145,
      wordBlock 18 60 0x535272561c9d934113d0c4c97922644099182ae90c03331e49102e459d128404ad852d64508cd4749521014b4bc52a31712c6443215bc85732364c9d274488d1d274a88d2d2c951325c68c510461811c7449d73171ac6aa3275cd040f4aa826c40c433328cd2761520ad483325e509a1e2ac6129594b587115c254409a2e328ad27594a1832759 ++
      wordBlock 18 5 0x9d92276a91266c9221122e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m2568.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨146,
      wordBlock 18 60 0xc9d934113d1aa497922ae90c033459d11c60480754033509c310adc456f1300c4d9314a8c5c4b20adcad672b61d12a3474925c689baa2a694c51049d712963c5c6b2288c9d734102d040f428d25eb09b94290d4a5182969527614b075482b520cd494b5352f12a8c4c432318d052c97944a0752c604b584951026eb0cbaa4b0d54c33c9d674288 ++
      wordBlock 18 6 0x246ab1912cad934b4949d931113⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m2568.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨147,
      wordBlock 18 59 0x11a60320acc833326a8991029400a6362a460c50331c4118464a981484052d2f14a8c9a234302d152f4b4b268acc5103144d1866498794c35c8a34962e26c40a41d290d4a5a5310ccc7aa328cd162e460b926604a1c1482b520cf12a8c4c4342a825c409b182ac6126704b1814670c5c43468825440961e29c61161e4a1812c35531c34288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m2568.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨148,
      wordBlock 18 59 0x34b13276489daa26c00c833459994d49d02374149d1c08979226440a918336a9102e4a9812d6451d25484052d2f1910c9a372b18d1c4b4749d2a234b4b26ea8c510461811c74c6aa32085d2aa09b1026e50a43529460a5a529e94c7aa328cd162e4a1c1482b520cf2161250b8979426c60ab18498d52d6125440961e26eb0a61d458792860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m2568.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨149,
      wordBlock 18 60 0x2668897a2246a89ba227648c91352d249b92320cd1666c4448991026c68a0352a460aba431c41201d499d92b594b5914033c446b115bc4c03215bc9a234302d1c48a9a54619b2085c8a234102d040d162e460b91d5c49981482b520cd494b5352f12a8c5aa32318c9d87414bd0aa09794499c14670d1a209bac29c60cbaa4a1812c35530cf4288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m2568.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨150,
      wordBlock 18 60 0x4699b248832c4d122ec444b1113c82374112d044f435b250ac9910264609ba429400a9182b694c033440b91c2b480752a60500ad4233c4d9314a8c6c6320adc8d932b18cad67411ad12234a88d2d2ca9a531440ca2e461831aa8d040f4aa829460ca334a0d52c1d520cd494b5352f135c26878ab18310ac9510268b928604a5852c35530cf434b ++
      wordBlock 18 3 0x9d92276a91266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m2568.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨151,
      wordBlock 18 60 0xc444f2764d044f46a9240b897922ae90c033440b91674471814033509c1474952d2d4c2dc4c031364c52a31712c6d73215bc85732300cad672b61d0c0f44a8d1c4b4749d2d2c971a31441275cc5c6b2288c9d70a435296952761c4aa31310c4c632318c9d87414b25e509a1e4b1809510268b89bac328accbaa49d652c35531c3175cc9d674288 ++
      wordBlock 18 7 0x31b12449992b5ccad934b5b49d914d49⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m2568.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨152,
      wordBlock 18 60 0x4b5309992276ab19124599b4113240b89d1027650ada5300ccc636440b9195b471811d64480d52749500ad4033509c14635c456f1300c4d93268dc9d2740a9d02b7468dd1d24a9a5314432081c82172288d040c962e290d4a51829694a7a5458b92c1d520ad48335252d4d4bc4aa31310250b926354a074951025650a61d498752c35531c34288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m2568.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨153,
      wordBlock 18 60 0x4ad3099a225e891a66d1524cb134599b4113d0c4caba4300ccc71031e49102e46119201d51d254840c4c03215cc9a372918d02b7415bd2d2d18604a19b2081c82172288d040c9b9429074a43529694a7a531ea8ca33458b9182e499812870521c312a8c4c432161d0aa346a8250b8971026878a635519c34688258789718268b8ca2b498774288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m2568.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨196,
      wordBlock 18 60 0x5a0b5694b5b52e3af68f21650d19486e52d696b5a5c1b9832a66853640cdd13396b4e9023ae9132464e999524455d25595b5758d615c5ad3230a98cbda34818d2a63cad8f34a50f1952065a1b9734a648599236668d9b2b4b1022e688bbac3440ce10239655304654111634c59d6632ce95344b62e368ccdb1336e5136664dd84b42e5a0765233 ++
      wordBlock 18 8 0x2d0d8b5a52de94d1943ac0d316155919662d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m2568.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨197,
      wordBlock 18 60 0x9a8acb5a539ea8eb03559015d5c58d723af68f216521b94b5a5ad698b48b5ac2d8d8db1b396b4e9023ae9136764e9993c60549115676561015d64589116b4c5b0b63285940ce528094bca5a1b992166a1b2e688bbac3440cd51039c61304654111604458d30b7022de88da3336e50e41d39c09362e4d91a322e9b0766c859b234d5944e1995c74 ++
      wordBlock 18 6 0x5852d33643840d561e58d2e3c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m2568.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨199,
      wordBlock 18 60 0x580b4d61e5411a54d62d694b7a53b4095a445757252d6396b4e9024c9995840561195d618cbda348194a0252f695206601d99214b9a239654ebaa4c119575c8c2063cf195346608598a20bb0239074e7023ac09362e4d9195c44599116c445b5316d5c8ea065a8196b466cca2d0b8d7943ac693d61559d23ca9973466aca398755c748eaa662ca ++
      wordBlock 18 4 0x3607a521e54919581e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m2568.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨203,
      wordBlock 18 60 0x559195d5c8ebc63c853640cd91336c6cdd943940ce5ac396b4e9024c91932664d9d93b614f1815244549d1584056119595b5891169595a56d6c2d8ca0232858cbda34818d2a63cad94bca52f69520664859923666ca9aa226cad2e688e5958cb3a3aa895344b62e2dc08b7aa350ccda333907536464e0b95c445b0756c4435650e71a4e58662ca ++
      wordBlock 18 7 0xb4355a0ae521e5587a3c359a8aceb03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m2568.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨204,
      wordBlock 18 60 0x94358e903580b5504695358b4362d694b7a53b409694b8ea00b02e3640cdb1b3940ce5ad4c0b9601d8d2065a1b99216648d9aa20ebaa3aeb130464e181575c8c2063aa88f3c63cf298214b7022ec08d433368ccdb9439074e7023ac09362e4d9193666559115833571116c445b5725a8196bc66cca2ee88d50335e513d61973466aca39c693961⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m2568.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨206,
      wordBlock 18 60 0x2e8d8dd035a0b5694b5b52e3af68f216521b94b5a5ad69706e60ca3640cdd1338468e5033a408e91a3ae9132464c9993b61541d1524456101595b5807562445a56632f68d20634a98eb3a3cd2940ce548196b26601d9aa226ac99b2b66cd22e688bbac3440ce1024c11938605411232ce953465cf2368ccdb9496b466c1d2e8b8d5134e5863aa9 ++
      wordBlock 18 10 0x2c694b036580b6501b2e694ea2b58d2e30858f0d66a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m2568.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨210,
      wordBlock 18 56 0xb8c0d5d5b598b5682d5a52de9adad999b4816e215d24479236b0f6b446ed303b511ad903b644d634c59d65b9a57a689ebacad346d4d64d8b936464d99937616c199b1a274651db9478235e88d7a912b066af40ad0d1b53c6dd03b832aeccabb40aed1a5a075ba66ad11ad074570cd661d6c205b9a274111e085b4112e102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m2568.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨211,
      wordBlock 18 57 0x16a2b5ad2ed8d655879634b7a6aab666575916c2d5b591b26676119dd9478a15e48579235e992ac3dab266b446ed303b5402dd10b9b2aec644e8b9634c75651e28d7aeb2d510b840ee2cab9c69362e4d91936665b1116d4c5b571b0666e919d19476911da7476e52d4746e119ba66b41d2d444b911138666e689e044ac11ad044⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m2568.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨212,
      wordBlock 18 60 0xb5b593c35558795d5c58875662d5a52dec8dad99ae51bbb461595b589116c2d6d205d24477651e1ad79215e48d7aa22b4ceb4912d274b5b46d6f1b644edd10b8912e4c9b940d5c7058d3167596eaa1d04675651e28dad35ad046b71c1362e4d91936664dd8558335b0756d4c6c199b8a96ea06b066b7111b88176206b446b43c6d4444e585baa9 ++
      wordBlock 18 3 0x1682b5ad2de5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m2568.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨213,
      wordBlock 18 56 0x57571662d7a6aad0d6b9c0958405ad71d84676a25e1ad79215e48db9b2ae902bb191575c7a689ebaaad346bcf1b411ad4d6b8b2ae71a4d99937614e0b956445711166445b1116d5c6e6a9ba8176911da7476e51e08d7a912b066b7112ecca4f585b0a96e119bba2ad11ad0f1b73455c7459875b0466c205b866ac11ad4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m2568.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨214,
      wordBlock 18 58 0x7491ad2464f0d5561e559195d5b5a0b5b1a5ad3c6b666b746d32464d9d93b615656d6c2d6c999b4816d2a5d84676649da89786b5e9957aa26e503b9b29baa87a68ab4d1af3cae2cab9c69362e4e0b958335b075b1a26ea05da8178235e88db740ee0cabb32aed02bb469681d6e205e885b84693961570cdb866ac40ad103b5346d513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m2568.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨215,
      wordBlock 18 58 0x5852d682b5ad2ee30358d2d694b761c1eb924c91957496c919b2666d205b88075205dd94786b1eba2ac3dab4c9b446ed913b9b2aec644e1813a2e55d65575c58d31b8607aeaab4d1af3c6e103b9c693761571116c445b571b06674651da4476e51ea44ac19ad113b7112ec44bb32aed0259d31ba66b41d2d5034e585b0466eeaad4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m2568.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨216,
      wordBlock 18 55 0x1b2856d216b6f14f0d5682d6c6953b6155d25574c5b0b5b88579236b500b446ed244b644ee6ca55d71596358d31b0856e695d59478a35ebaab54413761571116c1d5b1116d5c6c689ba8176911da7476a05db9478235ea44b444ee0cabb32aed024f585681d6c6a9bba27a216d444b744d5c336e689baa9ac40ae102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m2568.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨217,
      wordBlock 18 60 0x5ad2ed6d64f0d5561e7a6a9ec857b236b646ad99ae8ca4c91936764ed855244549d1567656119595b58911695b5b0b5b2666d205d244749d1dd9479215e48d7aa22b246ac99ab4c9af182d244b49d2d903b644edd10b8912e503b9b2aec645658d5c7058d31d59478a36e2cab9c69362e4e0b95c445b1116d4cb7112d4444e585b8666eaa6d4d1 ++
      wordBlock 18 3 0x1622d5a0ad5b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m2568.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨218,
      wordBlock 18 55 0x1682b5ad2d662d5a52ed6445656d6b4c5ad71da8977651e1ad79215e48dac3dad6f1b644ee503b9b2aec6455d71b8607aeaab4d6af3c6d046b9c69362e4d91936664dd85564457111b8a96ea05da44769d1db9478236b066b4346dc44bb112eccabb4093d616c2a5b8816ee89d881ad11adcd1571d1661d6c206d513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m2568.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨219,
      wordBlock 18 58 0x74919d2805a0b6b6464c9193b6155d31595b5b0b5b266786b6d11bb5b46d6f1b640ee6ca55d7159636c215e9a57aeaabcf1b8b29362e4d9193666559115c445b0756d4c5b571b1a26e6a9ba8176911da7476a05db9478235e88d7a912d113b740ee0cabb32aed024f585567459d31681db7346dd134e1995c336e199baa96eeaae102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m2568.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨220,
      wordBlock 18 52 0xb8c0d3c3558d2d5d5b5a0b56d4b4c9196b5c6d205d24475205e1ad78911ea89ac3dab266ad326d274b4c0ed903b644ee5034e1813a2e58d31b9a56eaa1ebacad345d19476e51e08d7a236bd02b832aeccabb40aed1a5a075ba667a216d074b540edd134e5855c336c119b9a274112d044b5346d513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m2568.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨221,
      wordBlock 18 60 0x5a8ad614bb4c6d6b4b6d216e30358d2d32464ed856c2d6f6a9d27476a25dd94786b1e48579235ea89ac3dab266ad402bc60af346d11bb4c0ed674b5bc6e6ca4e8b9575955d715c7058d31d59478a35ebaaaf3c6d510b840ee71a4dd855c445b075ba4674651da4476e52b066b444edc44bb112eccabb40aed1a4f5855674741d2d4446c119baa9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m2568.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2568 : BetaIrreducible8Modes.m2568.Ranked models[3]! BetaPrefixes.p331 56 86 :=
  (((((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows12
