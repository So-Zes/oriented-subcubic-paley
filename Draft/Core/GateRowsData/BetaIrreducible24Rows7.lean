module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows7

def input0 : Chunk := ⟨44,
      wordBlock 18 60 0x9bc429180a56c2b610b694427010bd844c9113344549116b4499012d2e10ae848da128084a121286852a216d6872a21d948807620f5888da22f588d8223a08ad662cad8b696427090a0242f6912a24a89932ae901ea40ba90aea510296d6a71929d10a8076a0f6a8466a270a9326a918ab182ac64b01d6c488b132415a806560199092a2ea075 ++
      wordBlock 18 49 0x2c8d1903c6ccd105400191b094002ba41133849031244c491b12b244b4984d8213a0852ba2a8c8ad8242f5a50ba94aea635a9c60a807aa074a9236a840ab0b6c0f1b2102cc2db3442cd13b36b413a004e9015ac05b5818d606460195b0765022f608e9024c90933425480952425ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨45,
      wordBlock 18 60 0x9bc429180ae8444c911334454911bc8474a12340495a126484daa8407a10ae848da128685b5a1b5c8734a1d948807620f5888da22f488bd62b598b2b642f291bca4a89932b6901ea40ba90aea510296d6a63429910a73429d10a744aa01da81daa11ea8982a270a9322a4cdaa462ac60b01cac4c9b334818d010bc044c88a86642f0a7352a0f5 ++
      wordBlock 18 55 0x1ba20ac7a136286d881b1e0a9822ace902a640f1094002ba411d2448401246a14ae88d922a1e8ab222acc8b5922da4902b640ae903d646c9a52ba96d2a635aa840ab0b6c0f1b10a6c489b12b6c670b2102c8d0b30b6ccd0b344013a4056b016d606460199206d702260089c022f408bd8236408e9024c80932425a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨46,
      wordBlock 18 60 0x116ac45ad1234049921264e128084bda14a885b5a1a1b870aa1ca88734a201d880d622f688d822a1b8aa262da5902ae4232908ce42f2912a246f292a264cab9334a90f6a446e9440a52a296d6a5c5a98d0a64429cd2a7456a01da80d6a076a8982a4c8a9406a918ab182c02bb00cec270b1222ccd20634023600a56044c890bc24a8ba8476c4c8 ++
      wordBlock 18 59 0x1ba285e4a1b600665425050a4742b1912400491b12b2a10ab8499a136086d6e20f68920224898a9822ac88ad8e40f292b3a4b5ba499a9446a5b4a98d6a70b6a033aa102ac2db00d6c42db2102c8d0b30b6ccd0b344ecd15b36ac12f604d8014a8056b418d20635819920664c22f608e9424c80952025490a4602b610b694427011524454b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨47,
      wordBlock 18 60 0x76b022f408d90236608e902548096a426f10a460295b0ad8442f2112a044c911524454b11b28474a12348495a12d2c4daa8407a102e848da128084bd214a886d721ca88734a223688a0223608a86e2a1c8ad662ba1902ae423390bca4488912a24ac9932ae902ea52a29910a734aa076a9326a918ab192c076b03c82360873524a8ba7352c073 ++
      wordBlock 18 60 0xaa06eccd10646c1ba40940025010ac642ba411d2449001244049131246c4ac912b284b4984d82136484d9a1c2b883c6236688e9224888aa222b588ad8e2b648b19240f2918da46f192d6e901ba40ae91aca499a942ca50ba9446a5b4a98d2a807aa074a9222ac63b210ec8d2b2442cca8b32aecd10b344c136006348191006460195b066481b5c ++
      wordBlock 18 11 0x1ba2aa11ac8d106c6c24cc12c6e1b60903c64cd1a607aa01c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨48,
      wordBlock 18 60 0x96b426f10ad842ba10b694427010bc84488112a04549116a445ad11bc8474a1234849901264e128084a1212f48686e1c2a872a21cd28898222808a86e2b598b1962cad908ce428090bca4488912a24a1b92a224ac9930ae4cd2a446e9440a52a29caca734aa01da83c6a445a9326ac60ab192c02bb00cec270b1222cc2a056a21caca7352a11d ++
      wordBlock 18 60 0x92d6a902ab3640291d0ae802ba30ae904749124684ac912b2a13a086d9220ad883c6228588d922a888ad922ba48b5922da4902b640f291a2296d2a5b529840a634a9912a66429c60a7196a0f4a9222a48daa102ac2db03c6c670b1bc6c840b240ecc2db32b6cd13b36a013a0052a015ac056b418d20656819920664c1b5c089c02364093242549 ++
      wordBlock 18 5 0x2136286d8ac8d18856640f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨49,
      wordBlock 18 60 0x8e9023a50932025480952425ad0a4602b61109c04549116b448d21256c499084a02128484bda1cad873421cd287652226088bda23608aa262cad902ae42f2912a246f292a264acaa43da911ba52a295a8a5b5a9716a63429c64a734a9d12a83daa4c8aa462ac60ab192c075b334815a8066402360113221cac88bc242f092a2ea075ab196c4c8 ++
      wordBlock 18 47 0x1a660610a1b600940025010ac642ba411d2449031244c491b12b2a126684d821b5b88a1222858aa2e2a8c8ad6240f2903da448992b3a4ca9a5b4a98d6a7196a48daa102c489b133ac840b210ac8d0b3342cd1304bd8136004e8013a4056b015ad06348195b0765022f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨50,
      wordBlock 18 60 0x96a426f10a460295b0ad8444a81132444cd11524454b11b28474a12348495a1256c4992136aa10ae848da128084a1a12f685b5a1b5c872a21cad8734a20f5888da22f488d8226318ad662ba18b0b640ab90a0242f6912224a89a407a902ea42ba94a8a64429cd2a76b2a01da83daa11ba9336a918b03d6c4c9b33484548873524a8ba7352a0f5 ++
      wordBlock 18 58 0x6e8ac8d112c6e40f193346a819b30a6ccd105400191b06e9025000ac642ba411d20474912440491b12b244b4984d8224888aa222acc8ae922da4a50ba94aea5b4a98d6a807aa0f4a9222a48dab0b6ada4b03c6c6f1b234ac913b30b6ccabb3440136004e9014a8056b018d60644019180656c199206d7022f608d9023a4093342548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨51,
      wordBlock 18 60 0xae842da51152445a9116ac45ad11bc848d012568499384bd216d686d721c2a873421cd2876b2201d880d622f68ad662ba18b6964033908ca4ac892b2a4cd2a43da911ba44769440a5b5a9716a63429910a734a9d10a76b2a01da80d6a0f1a846ea11ea8982a440aa462ac60ab696c02bb00cec072b01dac4c90634042f01132222f090bc29cd4 ++
      wordBlock 18 59 0x1a6006e8a115a84d8a1b6285e4a21598ab3a40f1049981dad0ae90474912d26126684d921b64883c6236489bc22ac88ab322d648b69240f2903da4acea499a9446a5b4a9c2daa102ac2db10aec670b2342c913b30b6cd10056b015ad0634818d60646019920664c1b5c08980227008d9023a408e9424c8093242549096b426f10a4602b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 22 30 :=
  ((((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows7
