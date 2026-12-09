module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows9

def input0 : Chunk := ⟨51,
      wordBlock 18 60 0xab842b6110cc046f21266a12e686e721c54876b2201d89bc62da591bca4b4ba595a96d6a6142a01da9326ada5b00aec6f2b334816d105d44427412e304dac86b862da292d324b8caa46ac274b315015ad0654c199208b9822f608d9044c911524458d116b61a1b88b9a22f690bda9cd2a74aaa076a84cec076b13269528b04cc299a8b38aace2 ++
      wordBlock 18 12 0x86d9019138ad8e2b6491bc6902ba70b6a01bb30b4191006e701dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3330.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨52,
      wordBlock 18 60 0xb00d6cc2d04d901b9c076b02260089c025490a260291811420452812648499a12d2c4daa84a02161686d721dac882762280900ce428092d2e4daaa61629c64a76529daca80d6a19daa162ac25b1c2acd12055041b5910d104b4c909d2437492d324dacaa46815ad06648295b8889a4a89a44aea05ea81daac64b01da2a99a417ac5080a66a1a99 ++
      wordBlock 18 20 0x49804b0b869921b64892369260a9234290286d86cd940644e1a23912364c15a40ae942da7656a266a89dac02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3330.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨53,
      wordBlock 18 60 0x126484b4b84b9a1b5c875522b59900ce428092d2e4cd2a5b5a9daca91a2a4c9aa162aca5b00cec6cab334acdaa05b44298212e3214a986a861ae186d662da2909d24b4c92e324dac056b418d20654c195b08b9823a411324458d116b61a1b872b622368a86e4236932b6a05ea81dac06e88a822aa18ab86905ea51a29c6c10dd22ce2ab38acc6c ++
      wordBlock 18 12 0x6e901ae1b36522b63902b695ada76aac035b1636c5adb32b42ae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3330.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨54,
      wordBlock 18 60 0x91bda4c15a40aea01eb00d6c0b504e90146806e701dac09324258510ac044881264a10ee84a8212b0882d62ac9a407a9440a80d6a4c9a9bc6aca5b00aec488b344826f20b688438486a8626f28b68a94a9aa46815ad1132444e9116b61c15872b642f692a264c2da446e912ba846eac64b03dac4c988a8222b08aa864a0ba41ba9c6c0a66acc6c ++
      wordBlock 18 10 0x6e9049101244e26cab36501913902b640b5903ba448d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3330.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨55,
      wordBlock 18 60 0xb32b4136405b5818500644022600932424e90a1602b6110cc044881230848d2843ba122684b1a16d6882d62a899334a9656a6142a260aa162ac25b00cec488b344814c106d6428c285b461b5989bca427490dd294a9a5306a6f2b315022f60a56c42f68686e1c2d8889a4a89932b69ceaa817aa133ab192c0ee9282e905ea715014e910dd294e9 ++
      wordBlock 18 16 0xa400490012440491389236a48d06d8426ca86d8626caa9b281913902b640b591bdac40d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3330.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨98,
      wordBlock 18 60 0x676b1c17371221c9927282dcdaaa8676a260a9326a6f1b00cec6f2b344b10eec4d931616c64431b5cc9a272b61d1b2994a966d65cdaca52a6a6f2b09d2cdacc6d67291ad09d1999268179a0766a991ab9c702d6911ba44ae9ceaa744aa05ea846ec0eeb1327112bc856f2364d02b740b5641799a5c682d6905eb33ab26b1d04ada99aa53a74374 ++
      wordBlock 18 11 0x1cd94a9b2b1b61c9b29ac64a40ae9712c889b4035d2a259a64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3330.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨99,
      wordBlock 18 60 0xa64429daca9402ac25ab296ada5b0cc2c500b1ccacd12c4a831364c5b5b1910c6d732b61d1bc99aa166d65a9826b689c274736b294a9a5b46a732b3152cdacc5b471b59646b5a05e681d9aa5c6ae91c0ada817aa0f6ab192c0f6c84cf215bc8d9340ad641b9985066971a858a417a906ea51a29c54c8a832330c9dc74133d05cf4330d1ccb4374 ++
      wordBlock 18 14 0x73152c035b1306c5adc807b2226c89934035676b1ab61705cdc8507260a96d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3330.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨101,
      wordBlock 18 60 0xb12a6c58dc40af22e6d18d99ba467651a8406aa25ab616b695c84072141c99272d2e96d6a7652a4c9a9402ada5b0cc2c6cac43bb12b0c4cc31656c5b5b2b61d1b2b4b4b652a5ada2709d294a9a9ccaaceab09d34b4c681d9c076702b5c0b5a81daa133b01dac0eec84cd9850682d720b5c8ac32330c9ac742b0d0cc3473272e3294e9ab38b1751 ++
      wordBlock 18 11 0x1a488a9222a489a92372488a9b2b1b61c9b29991367656c2f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3330.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨105,
      wordBlock 18 60 0xa8982a4c1a9422ada5b1ccaccd2b344acdaac4a831344c5b5b1910c9bc72749cad674488d142346f2d2d2d9aa166d65ada2736b296d1a9ccacc54b36b31b59c9bcb270aca46b4b4c64275c06e706b5ca89a446ea0f6a84ceac64b03db109dc456f1712c84cf4749641b9985068275a8986aa66906ea51a29c6cb11a2c508c827722a0d04cf4330 ++
      wordBlock 18 13 0x1cc54a9c2b1aa166d719ba4676b1a2606b695c85072609cb4ba5b5a9910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3330.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨106,
      wordBlock 18 60 0xc646f22e6d1bd99b5c66e919d946b695c99272c2e9d94a9326a4e9a9402a508ab696c70ab334b10eec4d931898c6d732035c8c032898cad67415bd142346f2d2d2d94a96b68a94a9a5b46a6f2aa46aaceac9c2b4b4c642759992702b5c0b572a26911bb03bac4c9c446f46b166261a09d6a261aa99a43bac508c827726b172e3294e9ab38b1751 ++
      wordBlock 18 11 0x2c903d240dcd94c6d8599536656d9d956a56e902bb00d6c489⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3330.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨108,
      wordBlock 18 60 0x676b1a8806ad85c17372649cb4b736aa9c64a8676a260a9422a528ab096c02bb1c2acd12c4a031300c4d931616c64432280c9d272b61d0a034488d14234b0bd2d2d9b59736b2cdacca46b427464675999268179a0766a992911ba44aea05ea81daac64c4277112bc456f217364179a09da54a2c12bb1422c528b34ab2771d05cd9a996a66b4374 ++
      wordBlock 18 11 0x1cd94a9c2b1b616604dac64700d6902ba467695ada5c499a64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3330.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨112,
      wordBlock 18 60 0xc807b222604d90191006d701d94093242b61126484daa86d721b9c8aa262b6191bcb10eec4d931616c64632260c9a272918cad8746cad1c481b5909bca14e989bca4dacc52a726f2ca468199208bd842f6116b61c2d872b62226888da2a1b8a88e4a8992b27111bc5c4b211bc85cf40b58b09642b09282f2771d05cf42b0053a4299a10dd34374 ++
      wordBlock 18 10 0x136484d9489b2b26ca0764a10ad8688e2c64930571913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3330.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨113,
      wordBlock 18 60 0xd00d4146805b581dac0a1602b610b6944330123484982136aa122684a8216d686d7226f190a024cd2c4d931656c6443201dcaa8744a80530416d10b688438486a8626f28b68a4dacc52a726f2d09d015ad08bd823640a56c42f68686e1cad8889a22368a86e2a23908da4cadc456f1712c8d9222a08aa8722a0c9dc74173d1cc84374c9ccb4374 ++
      wordBlock 18 16 0x121404cd2c489a4c54c6a842ba4842b61a238b1924035902b7195bc817b2226c899b295b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3330.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨114,
      wordBlock 18 60 0x114204b4b840ba12a0871b21dac882d6226089bc64b4bc40bb10eec4a831918c6d732035c9a272749ca4632aa1d00af4033d142015410a46829820b688434410e104b4c136b21aa189bca2da2c52a726f2c9c2b291ad0d10195b08bd842f6113244549116b61c2d88bda423692a27211bd1d2622a08aa662aa190ac24a0bc8a8342b0d1c2814e9 ++
      wordBlock 18 14 0x49821a64c499a440d91237102bc646b2344c98db463604e9014680ad642da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3330.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨115,
      wordBlock 18 60 0x10cc04cea84b9a1c54882d62a898b6964cd2c43bb1300c4cc31364c595b2749cad87402bd0c0346ca05d4426f20a3082da2109d04b8c852a61ae18b68a4b4c92e3314a906348195308b9822f608e9042f61132444e911524458d870b61cea888da22e6930b710adc84cf40b588ac22ae190ac24a0bc9ac742b0d0cc34732053a62ce2c5d472732 ++
      wordBlock 18 13 0x3260e86e932488d240c278a840ae10ad8ae924636c98db4636076502b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3330.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨116,
      wordBlock 18 60 0xc656f201e054a01d940930425490a2604528126484b4b136aa102e85b5a1b9c882762280900ae428092d2f1616c595b16d6c64431b5cc9a272749caa674508d1bcb4b4b053041b59109d04b4c85b4626f2909d24b4cc5b4726f2ca46b4344056b418d20656c199208bd842f6870b64a89930b7112bc5c4b211b8aa67412bd0cc3470a0a66a1a99 ++
      wordBlock 18 11 0x25081364a2488892372488136501913840ae102d8807a4c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3330.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨117,
      wordBlock 18 60 0xc99d812e60765024c90ad6445081264a122684a0216d6869721b5c900ce4a1b92d2e4cd2c4d931918c80d72689c9d272898d1b28154106d64291a0b6884b8c86b862da2909d24b4c92e33270aca46b4274d0d1022e608dd023a40a56c44c9116362226888da22e68a86e2a23908db109dc446f115bd1dc7209dc9dc7470a10dd21a99c5d474374 ++
      wordBlock 18 11 0x1260054001ba4849821ba406b844d94c6d861a238ad6e2ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m3330.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨118,
      wordBlock 18 60 0x114a04992126684daa840ba161686e721d54876b2402b90a024cd2c40bb1364c54a31616c5b5b1910c9d272918cad874528d1c4b4b4b052a416d105d4429820b688438412d304b8c86a861ae192e324c6cc52a7291ad2d3015ad0654c22e608e9044c9116361a1b870b61cad88b9a2a1b932b710adc8d9340ad88a822aa18ab862ca50a66a2ce2 ++
      wordBlock 18 20 0xd2443495393550191b0ad8c44a9112b62b9c93057191ac646f201ecad8f44a9052a0152805b581d94076b02b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m3330.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨119,
      wordBlock 18 60 0xb6944508123484b4b136aa12a085b5a1c6c88276226089bc64cd2c41bb1656c5b5b1910c6d732689c9d272aa1cad674508d1bc814c10550416d10a308291a0a6082da2109d0438412d3216d189bca2da2909d24b4cc52a71b59c9c2b291ad0d1015ad0656c22f610bd845ad872b622f692a264cadc5c4a22a08aa6722a0d04cf4330d1c2a1a99 ++
      wordBlock 18 17 0x1ba41334a126084e121a6486e93491390e131aa10644e10ad902b6448dc644f195b076b02b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m3330.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨120,
      wordBlock 18 60 0x84a0216d68755220b59334b102ec4d931918c6d732300c9a272749ca4634508d1bc8175106d64291a0b6884b8c852a61ae18b68a4b8cc52a71b59c9bcb270aca46b43440634819530656c22e608bd823a40a56c42f611324458d870b61cea888da22e6908da4c2dc446f211bd02d62a998ab8642b09282e4ceac827742b0d1c2814e98b38b1751 ++
      wordBlock 18 10 0x86e92102bc646b2636d18d816d60765024e9133aa102e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m3330.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨121,
      wordBlock 18 60 0xad8449928407a102e8585a1b9c871521d54876b2201d89bc62da5900ae46f2c4cc31364c595b201dc9bc72749d0c0346cad2d2c14c105b4417510b6884b4c136b21ae192d324b8cc9bcb291ad09d015ad0654c22e608bd8236410bd844c911524458d116b61a1b870b622e68a86e42f6c44af2364d1d262ae1d04cf43300a66a2ce2c5d472732 ++
      wordBlock 18 15 0x21ba4d254e4d54840ae201e8ae7246f193057191bc807b46f1054a01b9c076b024c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m3330.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨122,
      wordBlock 18 60 0xc644f267604d90152806e701d94076b022600a2602b6111420499212d2c4daa8489a161686d721dac900ae4280912224b4bc4a031364c585b1898c64632280c8c032689c9d272a99cad874280d12224dacc9c2b291ad09d015ad0664823640a56c45ad8889a22368a86e423692a27112bc5c4b215b8aa662c25c9dc7412bd1c28437486a674374 ++
      wordBlock 18 17 0x25081364a126089223248806d844d9486d841913076481d95840b61a238ad6e2c64900d64c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m3330.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨123,
      wordBlock 18 60 0x765024c9096b428580ad844992136aa1226875521dac900ce4cd2c41bb12a0c4d931374c52a31b5cc9d274270d12a346ca06d6429820b6884b8c136b214a986a861ae18b68a427492d324b8c931b342740654c199208b98237411324458d8686e1cad888da2a1b8a88e4236932b7215bc85cf236488a822aa18ab87417310dd22ce2c5d474374 ++
      wordBlock 18 13 0x34953076aa10ad902b7195bc817b2226c89d32636c99db295bd18d812e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m3330.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨124,
      wordBlock 18 60 0xd00d74636d1b3813a406e7024c91264a102e86e721c6c876b222608ab2646f2c43bb12a0c54a31616c64431918ca4632aa1d1b2b47120a6082da210e104dac853a61aa189bca2da2c9bcb291a056b4199208bd842f61132445ad870561c2d872b622368a86e42f692a264cadc44af1712c846e22a08aa8642b09282f22a0d04af42b0053a4299a ++
      wordBlock 18 12 0xc983849101364b491013650226691b3a4c15c644f191ac807b2636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible2Modes.m3330.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨125,
      wordBlock 18 60 0xc889b295bd00d7460e04b1816d60614023300930424c90a1602b6110cc048c2123484cea8489a16d686d721c548aa262ac9c4d931656c5b5b1910c8983402b05b441b59852a64274c52a726f208d90295b10bda1a1b870b62226888da2a1b8a88e4a89c42b71712c856f2364d02d746898b09642b09282f2771d05cf4732053a44374c9ccb4374 ++
      wordBlock 18 15 0x4500124404cd2c48981b6189b2b26ca073a842c68407610ad8688e2c64c40af201e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible2Modes.m3330.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨140,
      wordBlock 18 60 0xc817b222629034ab612b094c792441791dac4ad85417351bcb105ec43bb2689cad874712252a494e929bc8a99a336b11b5949bc9291a4a6694374c52a71b59c9bcb427425e489a1b298d8aa1b2ae70c40d3183918134656d295b4b191460e51dc710adc44af115bc5c4b211bd02b740b5d1dc49528258591616461612771c9ac7412bd05cf4374 ++
      wordBlock 18 15 0x1126044999136452648a6ca336511b61c6d849a2329838cac9466492266498394c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible2Modes.m3330.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨141,
      wordBlock 18 60 0xc817b2226c899b44a9264409dac2ad84ada5336a91910475912da5505cd46f2521014daac407b12a0c4d931656c5b5b1b5ccaa8746f2252a496d126d64ada2336b11b594b68943745315314a9c9bcb42742686caa232ae90c5ad318d926764a06d295b4b1912d64c42b7115bc5c4b2133d02b4c732459591850461611c54d04cf4732c9ccb4374 ++
      wordBlock 18 12 0x32440c91344d9129822688c9dad28078c03548079226648d914035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible2Modes.m3330.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨142,
      wordBlock 18 60 0xd2a249ba4276b0aaa12b694cdaa4610127494b69546f2521014943c40bb106ec4a831344c9a272918caa874b0b252a49b5929bc8a70a2a468cdac46d652da252d3314a9c6d6726f2c9c2b4b4c250b49b1b298d8ab1b31839195b470b5295b51d27109dc42b7111bc456f215bd02b740b5d1a24c50831c28ca0b32c2d1c6cc8a8322b0c9ac742b0 ++
      wordBlock 18 17 0x1126044991126644d13126426a84a60e32a25102b4899122664a50d4035c40af2344d01bb46f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible2Modes.m3330.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨143,
      wordBlock 18 60 0x29ac4a6f149d252da5509c1478a5282f102ec43bb1300c4cc31656c9a272749cad874300d2d2c94a9253a4a78a45b4526f24b3892da2509d14d54c52a726f2d09d0942d25e48a63631034c42d31634c6364654d1c2d498d92676518d94c2dc42b71712c84cf40add02d74689d1ac747493282d16564715322b0d04cf433029cc8cb8c45d471751 ++
      wordBlock 18 17 0xa488c9221278ac6d849d9529838c4e931bc4cc2d481d9227448d91260e501db22e626e90a58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible2Modes.m3330.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨144,
      wordBlock 18 60 0x31e48cdaa4807527495204d48405250d4b4b536ab1656c5b5b2689c9d272898cad674488d1bcb4b4b25b449a9929c28a91a2a668cdac45b45299a509d14b4cc5b4726f2c9c2b4274d2d30942d256b4979226c6caa1b2ae7118134606d195b470552676c4277112bc5c48961626e70c50832c2d161645959185047153209dc8cc3412bd1c2b4732 ++
      wordBlock 18 11 0x1499233650999232a251992474a9201e4a50ca19d2aa64c02b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible2Modes.m3330.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3330 : BetaIrreducible2Modes.m3330.Ranked models[3]! BetaPrefixes.p331 29 59 :=
  (((((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible2Rows9
