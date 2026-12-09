module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible21Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible21Rows40

def input0 : Chunk := ⟨54,
      wordBlock 18 60 0x113344993126ae123684a1a12ae84b5a12f68686e1a9c870aa223688a0223a08aa262a998aa862c1d8b0962c2d8b2962ce58b696427090a0242b09282e4a1b928ce4a89932b6901ea42ba90d6a43ba911ba51029468a52a29d12a7652a01da8176a11ba9102a4cdab396c02bb046ec12bb04cec470b1222c4a8b132415a806642a075a8476ac65 ++
      wordBlock 18 45 0x21c2290e424ad10498018980a16044701244c491b1260e126084a9a12c684b9a13908704a1ca48aa722c8d8b2764b8b932364cd5a51629d2aa764aa48db044ecd0a04e8013a404eb014a80664c1998066a02260089c022f60933424f50a6604270112a044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible21Modes.m1090.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨55,
      wordBlock 18 60 0x113c048d01252c495b848ba128684b5a1c1c872b61cd2888d222368898222e08a8722a998aa862c1d8b0962ca58b2b642369286e4a3392a264ac992d2e4cad9332a4cd2a407a902ea41da90aea43ba912ea51029468a54629c54a71929cd2a73569d12a8076a11ea9102a4cdab192ace5b00aec06bb03d6c5280634022f010bc2911eb01cec4c8 ++
      wordBlock 18 46 0x9284ea0a5ab172c05304d5824ad111c04489112b449001244049538489a12a6873aa1d648aa062b5c8b2362c9d8b592428690b429c62a8276a48da9422c489b1236c4a9b12b4135e04d901366053a0195b089c022f608d9023660933424f50a460295b109c044cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible21Modes.m1090.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨98,
      wordBlock 18 60 0x6a865aa636a991aa996aa85c02b700cdc076702b9c843721cdc99372a25cb4b72e2e902ea41ba90d6a44769c2ca71529c6ca73569d12a8076a035a9326a4cda9476ac64ab396ada5b00cec076b046ec1abb1326c4cdb30ab101ec40bb109ec42b7111dc4a1b12aec4d9b16d6c5c4b1756c8077209dc8d932366c9bc7402bd00cf4133d1ccb211d ++
      wordBlock 18 48 0x64599ab4c72c4e9da2ab236c193c599b20cdd054f46d164199a08d6ad71c8327244dcb9ba419a9daaa9076a48da9316a50dab3b6c113b10a6ccedc48b3122ec499b1346c88d34113d18c746c9d1bc746f6d1dd9902e641d999926664d9a1c66d71a01d680d5a07668695a1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible21Modes.m1090.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨99,
      wordBlock 18 60 0x72641c9a872d2e901ea40ba906ea435a90eea44ba94a8a53a29518a56a29c54a71929c6ca734a9d12a76529daca8176a445a9322a4f0a9462ada5b00aec033b11a2c4e8b13c2c500b1422c5a8c40bb1280c4ab31318c4d9b16d6c827720b5c847b22b0c8cc32364c8d9b402bd00cf414bd056f42b0d0bc34330d1c499990681d6911eab196c4c8 ++
      wordBlock 18 36 0x7284ec01364599ab4ca738ac053d054f42d06419998536a871aa8c6ad71c85372441ca0ba718aa508c4a83208dc8dd346d266261999866a71a8586a261a9186a661aa636ae91c033706b5c843721cdc8a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible21Modes.m1090.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨101,
      wordBlock 18 60 0xa407a902ea44ba9440a51a29500a734a9ceca76b2a01da847aa440a9182a4cda9402c076b03d6c468b11c2c4cdb13a2c4f0b1402c508b14a2cc6ab332acdaac407b102ec42b71286c4abb1300c4d7316d6c80772035c827720adc82d720f5c8d932761d09c342f0d0cc34672d1a27468ed1b2b4749d1dc990aea447a9cd4a83d6c4c8c42bb1716 ++
      wordBlock 18 46 0x6ad31ca3172ac69da2ab2371226c83374609d1b47475164199a08d6ae71c85072441cb49a718aa41da9236a508ab096aca5ab6931266c8dd34631d1c0b477166141999266e71a01d68275a8406a161a8706ad65ab616ae65aba4701d9c840721c9c992726a9ca89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible21Modes.m1090.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨105,
      wordBlock 18 60 0xa53a29500a546295a8a71529c64a734a9d12a76529daca8176a0f6a9116a470a9322a519ab696c11bb04aec133b11a2c470b13a2c5a8b31aacccab334acceac445b112ec4a031284c4aa312acc4c1b1318c4d8316d6c827720adc82d72330c8dc326b1c9cc72749d04cf414bd056f4270d0bc34370d1a2746f2d1c499990681d5ca8bb13232360 ++
      wordBlock 18 32 0x6ae329ce2d1d4590666aa329c62a9422c113c82374711641b9999868675a8986a461a9586a661aa646aa65ab596ad85aba4701d9c0b3721c1c990726a1cb4ba41ba90eea445a94a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible21Modes.m1090.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨106,
      wordBlock 18 60 0x702cdc88372d2e901ea40ba911ba54029518a54a29cd2a73b29d94a8076a035a846ea4c9a9336a4f1a9466ace5b03d6c11bb04aec133b1326c4cdb1402cccab334acceab36ab101ec40bb10adc446f1280c4aa31310c4d831364c5b5b201dc827720f5c8a832300c8cc32370c98c72731d02cf42a8d0cc34370d1bcb4749642b9c0ab72a2f2360 ++
      wordBlock 18 39 0x19026a409990a66ad31c953725ce9ce2a768aac8dc833746d1682369ceaa9236a508ab096aca5ab692c036b044ec4e9c4a9b1616c80b74328d18c746f1d1c459958666499b9c66e91a01d680d5a8986a561ab596ad85aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible21Modes.m1090.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨108,
      wordBlock 18 60 0x6aa25aaa16ad65c076702cdc843721cdc880722a1c99372d2dcb8ba407a902ea41ba9076a446e9500a70b29c64a744a9d15a8076a135a9406a51dab192ada5b046ec1abb12a2c500b1422cd12c42af1280c4aa31318c4d9b1712c5d5b201dc84d7215ec8a832358c8d9b2370c9a274033d052f42a8d0ac34330d0dc34689701cdca8bb01cf2360 ++
      wordBlock 18 43 0x1aa0c64599a18d6ad329c12a768aa40db014ec18bb064f1666c8437475164199a8b0a419a9c2aa764a9daaa9076a488a9436ac2db044f122ec499b2636d0ca34711640b9906e6656199926664d9b5c68075a03568695a1ad6a201a8986a561aa64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible21Modes.m1090.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨112,
      wordBlock 18 60 0x933424f1093d425a5096b4295b1132444cd116b4494b1256c49938487a123684a1a12ae84b5a1c14870aa1cad87356223688bda2a1c8aa262a998aa862ae18b0762c258b0b62ca58b2b642369286e4a3392a264ac992d2e4daac407b102ec427b111dc5b5b1712c5d5b201dc80d72135c857b2364d00af4033d02bb4133d1a27468ec42bb211d ++
      wordBlock 18 50 0xd18461c228768a2a0cc843746d106468235c09634259d113c444f51240c49131254c49731260c499b8499a12a684b9a1d92876562b5c8b1922c8d8b2762ccd92e2e4c0a9364b1266c4d131656c5d9b2274c8dd34113d18c746a9d1bc412d604bd81366056b4195b06648199308bd82364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible21Modes.m1090.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1090 : BetaIrreducible21Modes.m1090.Ranked models[3]! BetaPrefixes.p331 32 41 :=
  ((((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible21Rows40
