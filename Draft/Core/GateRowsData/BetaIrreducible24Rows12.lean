module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows12

def input0 : Chunk := ⟨148,
      wordBlock 18 60 0x298d4a6362a460ab182ac6caba4310b4c48831400c548318d8ca8b32c6ccdaa4407916d64656d1c2d47351201d498d927494a07529594a56d2d60518c5463651bc9474851d25495a52d2f102ec446f1280c4a1b1360c52a316d6c5c431918c82b72119c856f2364cac6740add122344a8d1a234689d1a3b4748d2a2caa1946561295851d2b10ae ++
      wordBlock 18 60 0x26d8926cc526449ca82aa212363500c49c2d276a8ada431a24c7103244ccac944d81136445b49179245e5118d2466491d6047589223548d912b604ad9149925364b2488c92372500c95232688c9a37268ed122f448dd12b74903d244f4a89d2d24942d250b894a8256b0963625b58971025e489910268789b1826c6c9ba427650a01d290b4a501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨149,
      wordBlock 18 60 0x26c609ba427650a01d28474a5ad298d4a6f12a460ab612ae8caba42b694c033306acc42d3286d167645b59181b46101191046d711c2a480752260489c12635499d927494a10129184a5652c604b5912da5500ad4033509c146705206d48425256b111bc44771364c5b5b1712c846f2159c89832300d00cf4270d19c897162ae84c632c5c5b211d ++
      wordBlock 18 56 0x246a89ba23364d274cc9b209992276a89dad29320c63531e44c9103264ccac933648cdab336b51260449d9179245e5119924664d1c60476a9236451bc549925264d4b495364b1260c499b1500c5b4b18d0c81db215cc94032505c99c32b18cad934076d0c1b44c8d14034710d244f4b49d2d28911e25e489794264409a1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨150,
      wordBlock 18 60 0x29400a501298d4a9182a870ab182ae8cada531220c500316b4c63631e48ca1b32a2ccb4b44079102e459d9181b460791d64480752635499d927494a06d281d4a5652da5500cd4073519d9474851d2548435256f10abc446f111dc4a031360c4d9b14a8c5c431712c64432119c857b2300c8d932366d00af4280d12234689d1c492958c847740ab ++
      wordBlock 18 54 0x272a31b60266489d10276a8a68931a24c71031c44c99332a24cd92336ad136044d9917924664d1d60476a9236448d992674509cd427651e494992c499b1912c89932274c92232548c99db2688cad934273d122f44abd19db4913d256f4a89d2d24942c250b894a825c409792264409a1b26c6c9c2c280d4a11d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨151,
      wordBlock 18 60 0x27650a6362a86caa1c2ad64aba02ae90c033316a4c5ad318d8c79232d2d102e4606d195a4656d195e468711dac481d52260489c12675499d926f149d2529594b5914033501cd4270519d946ca51d25474e5206d48405210d495ac40bb10adc456f1364c4d9b14a8c81d7215ec898326f1d00af4033d01cf40add12234688d1d24aba14b197474a ++
      wordBlock 18 55 0x9b62c511b1b62c9533444349d309992276a09daa29220a48d2b680c79031e44ca8832b24cda8336b5126045b49179245e5118d2466491c2b471811cd24758923644ad91427352643102bc49832073c81db215cc89932480c92232670c99db2688c9a37448dd19c34a88d2d24901e250b0942e25e489a1b268789ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨152,
      wordBlock 18 60 0x26c6c9d94276b0a01d29414a635298d8aba02ae8caba42b694c1ab310a4c42d318c4c63632c6d102e45b59181b460791c2a470b51dac480752260489c12636499d528194a8652c64500ad4033509c14631519c14840536ab102ec446f111dc52a31712c80d720f5c846f26f1d00af4033d02b74270d12234689d1a3b47122a864c632c42bb211d ++
      wordBlock 18 59 0x123a349b349da8276a8a48829334c6f131e40c9133264cca8933648cdad449111260449d1167445e491794466491993476a92264489952845508cd4240519d547925240d49135264149925264d4d92c49831912c644f2264c8c172480c92072488c99c32688c9a3726f6caa2744add2a274b1b250b4942e25c48979025e4899902686c9a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨153,
      wordBlock 18 60 0x298d8a6f12a460aa1b2a870ab18300acc429310b4c4c8318c4c6ca31c48cb4b440b9181b4610119104656d195e480752035489812270498d526764a07528404a56d2a194b1812c64501cd4270518c546765210d4b4b530af102ec4c031364c4d9b1710c5c4b20adc857b2260d00af4073d02b742f0d19cb4689d1b289a1c298c4aa19c42bb111e ++
      wordBlock 18 60 0x46d99274c270b4a4c8318d4c68e32a24cac9330accc2d44981136444d991c60471891cd247449215e48d91236649d392a604ad914240509cd4276523414910c49831266c540316d2c85732264c92372500c99c3268dc9a3b2b18d12b74500d19c3468dd1bc34a89250b4942e254009712264409a1b268789b1826c789c2c28074a03529400a635 ++
      wordBlock 18 2 0x29a34ca8e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨196,
      wordBlock 18 60 0x358d0d6d135e48d99336870db1b36e8ce48d39334e7923a868eb4c4cd9936364dd3939024f0b53d644f6893daa548d15274558c95636559d156d15656d5d6458075624459d3168435a409695b5ad316c2a5b0b56c648c99a33668eb263c29948da524494a1a548195b465a1b968725a8997346624498a1664cd9a8666b4c9b0aa6cd52d0a65234 ++
      wordBlock 18 58 0x2e218e5ab3a215390554c0d595e58c1632f58d11a54439521a62432d214b9922ea24bb6636648e9034c0d933644f695515b561195d1358d9166cd59c4968195a40d6b4b5b45634858dbc63a668ed9a501b9491a54c995b5a5a6496d725c649764e602d982b664c999a366b4b2d204b5052d6b4b6312d8d8b7922e408bba22f688d481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨197,
      wordBlock 18 60 0x9b694b5062d6a0b5ad2d8d8d033358d8d71235c58d7943686cda1c36e90dd9439234e6ca3a408ea8c3ae91302e4c99936364dd3939024f1953d64549115274558d15672559d1595b5765166ca59d31681b5a10d69025b1896d648c8da32468ca0233668f0b23cac8f34a52449686e5cd298a0264859ab293c625610d6842948d2528498a126a1c ++
      wordBlock 18 60 0x8d11a544395322602b9890e6c2b2d214bb662ee80bda53406cd48035210d99036a30e48839230e54c396b0e81b3ad2cedad4c0d930764cc1933644dc5938454e4193b664f449523355c595846564415b4c5758d636459c4969005b4496dad8c0da30f68ca16342e8e99a3b668f196524694bca5a6396d725cd0976926242991166b4b9b18a6c64 ++
      wordBlock 18 8 0x2e214b9952e640d54c390ace88554c015306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 62 70 :=
  ((((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows12
