module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows8

def input0 : Chunk := ⟨55,
      wordBlock 18 60 0x123404b4b8407a102e842ba1286872b61cd287356223688b8222f689bc62a1c8aa662ac98b2962cad900ce4a8992b264c2d932b64cd2a407a902ea42ba90eea43da912ea51a29500a54a29910a64629c64a8076a035a81cea270a9336a6f1ab192ace5b00aec033b01aec270b11a2cc6ab344acd2a0634042f01132222f08a86642f0b01cec4c8 ++
      wordBlock 18 54 0x9184424ad0931429000ad702b64112b444ed1240049021244049121246849538489a136685bda1b64873aa209d882b6248d8ad722b64902b640f590a1a42c091226448d91a3a4b5ba718aa48da9422c8d0b2402c91004d9814e805b58191008980227008d9023660932424cd0a460295b109c044cd113a046ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨98,
      wordBlock 18 60 0x681cda07668675aa646aa65aaa16ae8dada5700cdc076702b9c84372649c99372d2e90eea446e911da5b5a9c54a744aa01da80d6a073a846ea4cda9416ace5b00aec033b01aec11bb04cec1abb1326c4cdb30aacd12c40bb1286c4d931366c5b5b1712c827720adc83d7215bc8d932366d02b74173d1a274b4b642b9c073a8476c073c42bb211d ++
      wordBlock 18 53 0x1991269235aa1c6ad71ab646b191c8537244dc95ba499a9712a70aa9d92a76aaa48da9436a5adab3b6c2f6b10a6c489b13a6c712c491b1266c4a9b191bc656f2234c89932274c99db295bcad8f40f5d0bdb4676d1b2746f1d1ddb4913d246f495bd2a274b0b641b9907664279915e646b599926664d9a64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨99,
      wordBlock 18 60 0x716a1c84372201c99072d2e90eea52a29500a56a296d6a5c5a9c2ca734a9d12a7652a05da83daa11ea9116a4c8a9402ada5b00aec033b09c2c508b16a2c6cab1bcacc6ab334b102ec4a031306c4d9b16d6c827720adc82d7215bc8a8322f0c8d932366ca4634033d02b7415bd09c34280d0ac342f0d19cb46f2d2d2d9990681d6911eb1323111e ++
      wordBlock 18 38 0x6aa31c85372441c95ba718aa48da9422c5adb24431266c4a832898d02d74910641b9915e652a19850662619a6466d719ba4676519dac681cda0b568675a1ad6a161a9186a661aba46b695c033701d9c0ad71221c4a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨101,
      wordBlock 18 60 0x72649ca89a40ba905ea53a29500a54a296d6a5c5a9cd2a76b2a01da80d6a11ea8982a270a8bc2a4cdaa462ace5b03d6c270b1336c508b31aacd12b34aacdaac407b102ec427b10adc4a1b1306c4d9316d6c64631b5cc8077209dc82b720f5c898322f0c8c032364ca4632b61d02b74270d0bc34330d1a27470ad1d2590aea447aa0f5b132310ae ++
      wordBlock 18 52 0xcab334a09681bb12e6d0b01a48d6ae71ada472141c85272441c95a72e269c62a9236a508a96a6c5a9b1bc6c712b2342c910c499b12a6d0a1b4910d2a274b49641b9907666101985066161999266d719ba467651a01d681d9a09d68981a8406a161a9186ad65ab616ae65aba4702b5c27072101c842⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨105,
      wordBlock 18 60 0x709c1c4a872641cb4ba43ba94a8a53a29500a56a296d6a71529c64a72b29cd2a7652a05da83daa11ea89c2a445a9322a500aa462ada5b01d6c0f6b04cec270b1422c5a8b1b2accd2b33ab10abc44bb115bc4c1b1360c5b5b1918c827722a0c8bc32689c9dc72918cad874173d09c34280d0bc34749d2d2d9990681d6911eb1323111ec8d8340ab ++
      wordBlock 18 34 0x6aa31c8507244dc95ba718aa48da9422c5adc499b12a0c8bdb491364179906e652a195a866141995866e919d94676b1a19d6a101a9186a561a9986aa85ab596ad85aba46b695c075702cdc1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨106,
      wordBlock 18 60 0xa43ba90f6a446e94a8a54029528a5b5a9cd2a73b29d94a8076a035a9336a500a9406ace5b03dac11bb04cec4a8b1326c4cdb1422c6cab334acceac40bb111bc4a1b1360c4d9316d6c64431918c6563201dc80d7209dc83d7215bc8a8322b0c98c726f1ca4632b19cad8740b3d046f412bd05cf4300d0dc34689d1d274b4b642bb10aec8d8340ab ++
      wordBlock 18 50 0x6758b4a0964d819d64685cda9407254d995b676a9a48d6b691c1737244e9ceaa9236a508a9426a5a9ab296c330b16a712a6d0bdb4913640b99880664419958666499b9c66e919d94676b1a01d68275a0b56a201a9186a561ab596ad85aba4702cdc488712a1c88372649cb4b736aa901e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨108,
      wordBlock 18 60 0x72201c8837264dcb8ba407a902ea41ba911ba52a29500a54a29c2ca71529d12a8076a135a9406a505ab696c033b046ec133b06aec500b1422cc2ac40bb10abc446f1280c4c031364c4d9b14a8c5d5b1910c6463201dc80d7215ec8a0322a0c8ac32366ca4632958d00cf415bd0a0342b0d0dc34632d1d274b4b701cea11db01cf211dc8d8340ab ++
      wordBlock 18 50 0xa5e4aa585a9636c711b1e49926669221ab646b191c913a46ae9266a56b69712a9222a5adab0b6c330b1416c913c499b12a0caa872b5cd244d902e641b990766457994a866441995866649999366991a01d680d5a073681d9a19d6a201a9586a991aaa16ad65ada5701d9c0b371221c843⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨112,
      wordBlock 18 60 0x664c22f608d9824c90933425ad0b69444c91133445ad1256c499212d2e101e840ba123684a1a12f685b5a1b5c870521c2a888d2223688bda2a1c8aa862ca58b2b64033918ca4a8992b264cadc40bb1286c4d931366c5b5b1712c5d5b201dc827720b5c856f2364c8d9b2631c9ac74073d04cf415bd18cb468ed1c4b4732d2d2e2a19c42bb211d ++
      wordBlock 18 60 0x1344a109d8a83323440499812c604b981cd5076481d95076a82264092b424c1094142b5c0ad9044ad113b449131364a10ad8489a126684a9a1daa88276248d8ad7240ae906ae428691226448d91326463191bc64b5b92e2f12a6c644f191bc84cf2234c89932274c9237291bd12a7460ad18c746f1d240f4913d246c12f604d9815ad0656c1992 ++
      wordBlock 18 3 0x1d120943444c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 33 41 :=
  ((((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows8
