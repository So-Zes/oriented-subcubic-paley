module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows10

def input0 : Chunk := ⟨118,
      wordBlock 18 60 0xae84427010bc84488112a044c91152445a9116ac45ad11bc848d2126404993136aa12848686e1b5c870aa1cd287652201d880d6223588a0223a089bc62a1b8ad662b618b0b62c65900ae4033908ca4233909c2428090bca463292a224cadc42b31364c52a31712c80d7211bc89832364c9bc72749d00af4270d122344a8d1d2415a808e821cac ++
      wordBlock 18 60 0xae902da412d244d92136ae126084e8216d286e922a888ae922c648b5922da4900d646889286b1260c5b4b1715c644b1913c646f2235c8993248dc98d72675c9a232880ca4772959d00b74032d03cb4233d0c0f468dd240f4912d244f491bd256813a004e9014a806348195a0664c1b5c076b0227008d9023a408e9424c90952425ad09bc42b61 ++
      wordBlock 18 8 0x136404d93840aa1ba0c40ab274c076a82505⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨119,
      wordBlock 18 60 0xad842da5109c04549116b448d21256c499012d2e128084a1212f685b5a1ca8872b61cd088bda23a08aa262c658b2b640ab90a0244a89132246f292a224a8992b2b111bc4c031306c4d8314a8c5b5b1910c81d720adc847b2270c9d272918d02b7415bd1a274712d1d234749d2a2f4b4b056a018d008e8042f0113221cac90bc24a8bc5c5b2360 ++
      wordBlock 18 47 0x4d1386e80126604c181cd20940442761334a10ac8499a13a086e9220ad88e962a648aa2e2a8c8ae922da4902b71266c656f2264c9a372748ca5672b18d0c0f4716d240f4913d246b491bd2d6c12f604e8013a406348195b07650227008bd823a4093202548096b42918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨120,
      wordBlock 18 60 0x66481b5c076b022f508bd823a40933425480952425a90a4602ba110bc842f611324474a125684daa842ba128084a1a16d68687a1cd587652201d880d620f5888d6223688bd62ba18b0b640ab908da42f2912a24a89c40bb1360c4d9314a8c5c431910c8077211bc8c032364c9d272918d02b74488d15234689d1d274a8b115224a8bc42bb474a ++
      wordBlock 18 49 0x4d101364613a286e8813a207442403105e481cd5076a825000b6842da410bd4430011338491312d244b5b852ba1daa8aa222acc8ae922da4908d646f1c88d7248dc98d72688c9a372959cac634236d18db4903d24434913d246f495b04bd8136004e9014a8056b018d206440195b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨121,
      wordBlock 18 60 0x932425ad0a4602b590ae842da5109c042f210bd844c91152445ad125684993136aa12f685b5a1a1b86d721cd2876b2201d880d622358898222f489bc62ac98ae862da5900ae4033908ce42f691b2a46f29286e4ac89334b111bc4c1b1364c5b5b1712c64431918c80d72159c8d932918cad674270d1bcb47490634042f01132242f0c447b1716 ++
      wordBlock 18 60 0x86e8a41a9c69831b6204e8a102a85e4a1a60c40a81260073401daa076b42b640b6904b4984982126684e921a1a86e9223a5898d62ac88ab322ba48b1822d648b692402d908d71260c5b4b215cc88d72500c9bc3291dcac632b64d08cf4306d140346c8d1c434903d24434912d246f495a04e9015ad066481b5c07650226008bd022f608e9024c8 ++
      wordBlock 18 1 0x213a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨122,
      wordBlock 18 60 0xb69444a81152445ab116b4495b1264c4b4b136aa102e84a021a1b8687a1b5c870aa201d880d622348a86e2a1c8aa262b598b6964033902ae4232908ce428091222463292a264cabc40bb111bc44771280c4c031360c4d9b14a8c5c431910c64631958c8c032364c8d9b2749ca4632958d00af4488d1a274748d1d382360870b24a8bc457b211d ++
      wordBlock 18 60 0x84e8813a204e8c1d101364c4d95840aa1b669364c13000540015ab076a81dad08c0023a309400250110c004500136484dab850ba2266892022481892a62a8891a224b5bc499b215cc88d72488c9d23291dd08cf4273d240b4903d244f495bd2a274b4904d801364052a015ad06440195b06648199306d70236408d9823a5095202549096b42918 ++
      wordBlock 18 2 0x134444d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨123,
      wordBlock 18 60 0x112a044c91152445ad11bc8495a12640499212d2c4daa840ba128084a121a1b8687a1b5c872a21d94888d2223688982227088e8226f18a86e2a1c8ad662ba18b1964033908ce423690a02448891bca4a8892b264aca92d2e4cadc40bb10acc4a031364c4d9b14a8c81d7215ec89832270c8d932749d00af4270d1d27474e0664023a086873474a ++
      wordBlock 18 53 0x4d91136432634c9d301d90076a82ba40b6902dad11d244b491364a126084e8216d2876aa2a888b5922da4902b64688c656b195bc88d32363c92372636c9a23295bd08cf4236d09cf4636d256812f404d9813a004e9014a8056b4199206d701d94089c0236408d9823a40932425a909bc4295b0ae8442f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨124,
      wordBlock 18 60 0x9bc4427010bd84488112a044c91133445ab126404993136aa10ae84a02128484bda14a885b5a1a1b8687a1c2a880762035888d6226088bda23a0898c62ac98b1962da5900ce4232908ce423691222463292a224a8992b27101ec40bb111bc4a031284c52a316d6c5c4b20f5c89832631c9a27402bd00cf4632d1a2346890664023a0872b310ae ++
      wordBlock 18 55 0x3281e123544d901364f1305c607b2303ca06418d5076a824880ae904d9284e822a648aa222a8c8ae922c64900d71715c644b1913c646f2235c92232636c99d72688c9a37291dcaa274233d0c0f44add18c74636d1bdb4903d244b4913d246c12f604e8013a4052a018d6066481d94089c022f608e9023a50933425ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨125,
      wordBlock 18 60 0x10bd844c91133448d21256c4b4b8407a10ae84a1a12f685b5a1a1e86d721cad8734a201d880d62234888d6226088bda26318a86e2a1c900ce4233908da44c89286e4a8992b224ac992d2e4cd2c40bb1306c4d9316d6c5c4b1910c807720adc8d932366ca463402bd00cf4073d02b74270d0c034672d1a2418d008bc042f0868722a19c42bb1716 ++
      wordBlock 18 58 0x54181b660a9824285049801306054001cd0073481cd5094002b6410c0044ce1334a1260852ba24858ab222c648b2a62d64902ba423590a1a468991a3b1260c5b4b2235c92372635c9d3b2b64d08db4631d240b4910d246b495b04bd8136404d9818d20656c195e06d70226008bd422f608d9023660932024c90933429180a56c4270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 46 54 :=
  ((((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows10
