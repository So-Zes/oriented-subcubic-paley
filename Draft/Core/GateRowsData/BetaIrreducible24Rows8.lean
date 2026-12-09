module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows8

def input0 : Chunk := ⟨52,
      wordBlock 18 60 0x52a015ad06440191806648199308d90236608e9425480952425ad0a460295b1152445ad12648499312d2e101e840ba128086d721ca888076223688a0223608a86e2a1c8ad662da5900ce40ab90a024488912a24a89932ae901ea40ba911ba52a29910a71929d12a8076a073a8466a918ab192ada5b00aecc2ab36a8195808d821c2c92a2ec073 ++
      wordBlock 18 60 0x6e8c4d9386d821b669364e902aa611aa81baa10c150009414291d0ae8c450011d24490012440491b12d244d928457a126684d82136486d7a1cab8899a2366892262a888ad622b648b592448991a224b5ba499a942da50ba9446a5c4a9c2aa70b6a264a9222ac63ab6b6c032b09dac42db1226c4a9b1416c632b2402cc2db3442cd13b36b41366 ++
      wordBlock 18 3 0x1ba2aa07aa846⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 60 0x8e9424c90952425a909bc42ba1109c044881132445ad11b2846f211d2848d21256c4990840ba128084bd21a1b86d721ca8872b6223688e822a1b8a8722ba18b1964033908ce42809122244a892a224ac992b2a4b4b930ae4cd2a407a902ea52a29c2ca72b29cd2a81cea445a9326ac64b09c2ccd2b36a815a80664023a0116a2a075ab196c073 ++
      wordBlock 18 55 0x21b62b234424cc903c6a01cb206c199506e902ba00ae9046f112b244aca84d92136684e8220ad883c6228588d9223668aa222b638ad922d64902b640f291a224b5ba5b4a98d2a66429c65a76b6a488a9236ada4b03c6c670b1bc6c840b210ecda804d9813a004e9014a8056b015ad06348195e06648236408d9823a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 60 0x96b42da5109c042f61122044c91133445ab116b44990126484993842ba128084a12128684bda16d6870aa1cad87652201d883d622368898222f6898c62ac98b1964233909c2428090bda4488912a24a89932a2901ea40ba90aea446e911da510294a8a56a29c64a72b29cd5a744aa01da846ea445a9326ac60ab192c033056a01990872b2ac65 ++
      wordBlock 18 50 0xb23462ace903c6cd9009414291d0ab242ba00ae9046f1124684ac9842b213a0852ba22848aa222a8c902b640f590bd6468891bc646f6a70aa9c60a9236a840ab0b6ada4b03c6c670b1c4ac840b30b6ccd5b344c13a004e9014a8056b018d606648199307650227008bd823a40932424cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0x1132444cd1152c48d01256c4b4b840ba10ae84a1a12f686d721cad873421cd28807620f5888d222358898222f6898c626f18a8722ac98b2b64033908ce423691bca4a8992d2e4c2ba407a902ea42ba9500a5c5a98d0a64429c64a734a9d10a8076a073a847aa260a9322a4cdaa462ac60ab192c072b09c2c4c9b334818d08687242f0a83d6c073 ++
      wordBlock 18 60 0x69881a600ac78150606c7826cd0a98240a905100150006354250012408491a12b244aca84d9a1d6488d9224ad8ab222b64902b640ae90bd644ada50ba94aea5b4a9712a9236a4adab0b6c0f1b10aec42db12b6c843b2342cc2db32b6ccd0b335412f604d9818d20635819180656c226008bd8236408d9824c80932424cd09bc42918109c042f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0xd09db42f6d152f4676d2a274b1b64079915e646ad99926664d9a1c66991a01d681cda0766a991ada5700cdc076702b9c1ad7210dc99372a25cb4ba40ba911ba5b5a9d12a7456a01da83daa11ba9336ac64ab696c02bb03d6c1abb1327102ec456f1286c4d9b16d6c5c4b20f5c857b2364d00cf40add1a274b4b642b9c073a8476c073c42bb211d ++
      wordBlock 18 60 0x652b99912671919daa68579a48d696b5a81d6a56dac646b6b5c81a7256dcb5ba46ae942ea56b69712a644aa5adaa46eacadab6b6c0f1b09cec2f6b10aec489b12a6c5abb16b6c6f1b1c4ac902b244eccadc446b1264c499b195bc657b215cc88d72264c89d322f5c923724adc94172635c99db268dca46f291dca56f2a19caa272b64d03d74233 ++
      wordBlock 18 8 0x68071a15ca40aa91aad00c740f1646a99266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 60 0x700cdc075709c1c488716a1c8407210dc99072d2e902ea540295a8a5c5a9910a71929cd2a7442a0f6a847aa260a89c2a445a9322a918ab696c0f2b0bc2c4a8b16a2c6cab334b102ec4a031364c4d9b14a8c5b5b1712c64431b5cc82b7215bc857b22f0c8d932366d00cf40add0bc34488d1a234b4b66641a075701ce911eab196c073b1323111e ++
      wordBlock 18 48 0x67189a15ca9b232a8864e819da869235ada472d6dcda8736b695aca56b6a6f0a9bdac273b16b6c6c8b24431266c656f2285c8c1b2488c99d72688c9a37295bcad934233d09cb491ad256f4a88d2d6d902e6457994a8656a19910668719ba467651a07368e81aa646b695c02b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 60 0x68075a07668981a2706a101a9186a865c072701d9c0ad709c1c992736aa9440a54029716a63429cd0a744aa0f1a847aa270a8bc2a4c8a9336a500aa462ac60b01cac2f0b1326c4cdb1402c6cab36ab102ec4a1b1306c4d931712c807720f5c847b2159c89c322f0c8c032364c98c72918cad6740add0bc34300d1a2746f2a447aa0f5c42bb1716 ++
      wordBlock 18 60 0xc9d334031d03c5915c649819266661199a60676a9a15969235a9596b181ada16b691c489716a5c95aa5c4aa276a9226a48da9bc2ada4b03c6c489b16a6c6f0b1bc6c8d0b2442ccadb34431636c59db16d2c8bd3248dc9a3726f5cac632b64d08db4272d0bcb4489d1c43495ad2d274b4a6407990ad646b19840664419918666499b5c66e919dac ++
      wordBlock 18 11 0x1cd91c6d8b2a8ecab219c6068571c991736a691aaa9b231362⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 60 0x71221c5a872101c8427220dc99072a2690f6a446e95a8a5c5a9910a72b29cd2a7442a0f6a846ea11ea8982a2f0a9116a4c8a9402a501aa462ac64b03cac270b1222c4a8b1b2b10acc456f1306c4d8314a8c5b5b1712c644320adc85672260c8bc32689ca4632b19cad6740add056f4270d0a0342f0d1d274b4b66641ca8bab196c4c8c5c5b2360 ++
      wordBlock 18 54 0x67189cd90a9b22c711c6d832a8c6656d9a6666e81a9596a56dcda8a511a95aca56b69d13a9bc2adadb133ac5adb344f1266c656f22f6c9a372748cad8342f2d0bdb4306d1a374903d244b4913d246b495bd2d2191ac646b594a866441995866e919d94681d9a3a06a561aa646ad65aba46b695c072706b5c270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 30 38 :=
  ((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows8
