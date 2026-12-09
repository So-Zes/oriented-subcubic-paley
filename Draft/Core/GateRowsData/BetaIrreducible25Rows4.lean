module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0xd80af3636d80b834450d21438400e20058408f19262401941465ad8f68a5a1b96b265cd19765262449b0b73302cda275303d58c756d1d9a3767120ce8c39030e64c55051933a3ba3976566acecc0af3303d40d75305d5c57601e0ce8033a41664064c98ca02528094a1a62809a8675280d4a1b62801664e52849aa333286d8a125cd598a1b668e ++
      wordBlock 18 1 0x23a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1138.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0xe40058408ca1632f00d20439021656e3c628f2a65a199686e5a1c96a265cd198a166c2c9b0b66cd2ccc0b3689cdd3b5073d456f5631d5b476244d8a176712d9d3033630e10c54851533458d519538695e8e98e3b63ccd8f50351634058d219320695b8f0b23c2d94a1a6a19ccc035286d4c035716d8c00336619336523498a1b611ed8c1b674e ++
      wordBlock 18 3 0x33035cd9c83840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1138.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 60 0x2d8d8bba235204da193686cda1c36c6ce7923ac6936314d9d938464e4093da24f6a956d15656d5d6459d316c2a5b0b73689d49135274d4c0f5364d5b4760add846b6244d8a176364d9c4b674c35e553903573555d95ccc0f5035d43d7511dd4c14d7923a8653c2c4f0b53c64558c96843ccd90b429394173286d8474bba34e10d674ed8a1b668e ++
      wordBlock 18 7 0x16daa5b6b736f1d4570eaceccc14b631⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1138.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0x2d214bba0cca17515e3686ceb4c559d15d945a1173302d41cf5234d49d36364d9a33668dd9b28bb63352153d63561155d95cc0af3363d41d752852d400b5a82d6b4bba435400d63635c58e5003a86d38404f0b13c644f19556725610168405a10f3284ccc035300d4c1b5712d5c5b62804f18958435a10b3366d4a1362844e10d674ed857b6306 ++
      wordBlock 18 3 0xdace36c78eace⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1138.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0xcc1d730f556344b4832d21569035a5673285d8c0cb6312d8d8d48139214ea8c3ae9168455b1935274d4c0f56d1d8077668d2d40cd48539b393d63573555d9559b3b3303d41d4b42d2d400bba435400e5003ac6d38404f0b53c645610167495a1016958cc2b73300ccd835286d4c03615bd8a00b4292d404d711558c73286d4a136284d8a1b668e ++
      wordBlock 18 2 0x4e3473035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1138.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0xd4074b4855764b32852d8c4bba236864eacc3ae91363155e45674c5b0b56d64cda2752f4d4d9356d1d82b7615ad8a17668dd9d30d48539b38ea1e5735566ced40d750f5d4a14b42d2d400bba435c58e5004e1013c2d4f5915676561016840cc2b73300d4a1b5300d5c48b4292ee84d7914e1093d625a10b30aecca1b674ad847b6286d8c1b668e ++
      wordBlock 18 4 0xcc0d730f5cdbc7515c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1138.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x56074d48039220ea8b5a40f3305d4bdb56d6d82af62832d2a4bba235204e5ad5664d681d5b0b73266ccc0b5749d9b28d63539b393d63558d55d9559b3b3303ccd8f5035d4474b42d2d400b50535400d63235c58e50039404eb194e10156725610158425a06d6840cca035280d846f6280d9a24b50135c4538424f189681accc1b57112ee8f6306 ++
      wordBlock 18 1 0x16dab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1138.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 59 0xb6f2d4570b483cc1cce4883aa2558465734b515ed4918b7922ee88d48136870dba43ab30eb4c4e1195d945b0b33246cc99b3362cdc475234d49135303d8910b42b4e40f62462d400d50035e48e50039404ea1b4f0b156365a06d68435a5633280d4a03611bd8a0366892d404b5a935404d7914f589674accd9b57114e10d674ecc2af674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1138.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 60 0x396ad6c2b5b6a96dac2ee80e4884f18333052ee88d7943ab30eb4c55e4559135664d5d645b0a96c2d5b1973362d446f5274d4d9356d1d856b668c2d0ad39034f0ad5845574555d95ccc0f5075d447752852d0b4b5052ee90d7923a86d3840558c9584059d25681b5a1033280cca135280d8a00bba135e453d6259d29681a5a56b5284d8a10bba3 ++
      wordBlock 18 1 0x330f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m1138.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 57 0xb4852ee8169032d204d4813aa3168455b1896c65ccc0b5283d5d24bb6335214d79539b38eb1e4e40d3d63561155d9559b396846ccc0f3363d41d75285d9b38b5002d6b4d50039400e5014e1013c644f19556765610167495a101695bcc2b73280cca135280d4c035306d5c4b5716d8a00d7114f18b3306d4a135711d8a136306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible25Modes.m1138.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 59 0x3501dd5b54b485352015958cca14b6362ee88d79436e90eacc3ad3136364f5855d9459d333362cdc475283d4d9360add8d93674c2d40cd485358d4e6ce3a87956355735566ceccc0f3363d43d4b42d2d400bba435e48e5004f0b53d645a561695bccc033360d4a035286d8a00b4292d404bba135404d7914f589695acca1b5711d8a1b668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible25Modes.m1138.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 58 0x5b0ad6dac560753c60ccc1752f6d5b58bba235e50e5ad3ab31599357351681d5b0b73362cdc5b52f4d4c0f56d1d8d93674c35e54e6ce4f0ad56355765566ce5a11b3303d447766ce2d400b50535400d63239401384056101584259d256840ccc033364d4c035306d846f6300d9d24b5a935e453c625a06b3306d9d28bba3d847b6306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible25Modes.m1138.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 60 0x2ee88d48136870eb4c4d8c936764e1193da259d316c2a5b0b73246cc99b3302cdc475244d49d35303d4d935749d89136364d9d30d6354f58d5635576575035d447762462d6b4d500358c8d79239400e5014f19156365a10d695bcca033360ccd935280d846f62802d404d50135c44e5054f0a9681accd9b5711d8474bba34e10d674ed857b674e ++
      wordBlock 18 4 0x560755846ccc17515e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible25Modes.m1138.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 59 0x15959cc98cb48535e40e5a8d457b52462ee88da1c3ad31363655e455d6459d316845cc99b3362d40cf5073d456f5234d49d356d1d8d93668cd9a34b42b2ed8cd7954f58d5845576573363d4a1762462d6a0bba435e48ea1b4e1013c2c4f19556365610167495a1016843cca033284d4a0362802ee84d7914f589674ad4a11674ed857b674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible25Modes.m1138.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 59 0xe5a85a40f3305d8c0cb6312ee88d79436864ea8c3ac6936364e4093da255b4559135664d5d945b0a96c2d5b1975033d446f56d1d9a30b5ab35e54e6ce3a8793903574555d9559b3b302bccc0f5075d447753052d6a0b5ad2ee90d63635e48ea194e1013c644f19558405a06d6840cca035286d8a00b4295a06b3286d4a1362842ee8f668e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible25Modes.m1138.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0xcca14b6312d8d8d48136864da1c39335674c5b0b73302d456f5364d5b476244d9b2b674c2ed8cd485358d4eb1e4f58d5cd5ccd8f5035d43d752852d0b4b50035c58e5004e1013c2d4f191567256101681b5a1016843cc2b73300ccd935286d4c035712d5c5b63002d0a4d6313a8713c62558c558435a10b30aeccd99384359d3b611ed8c1b668e ++
      wordBlock 18 2 0xd5b54b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible25Modes.m1138.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x268789b5c26e90a41d290d4a50029694a5ad298c4a6f12a864ab182ad84c42b31220c500316a0c63231b28c6f231e48c7aa328cccb4b465611c2c471911d5c476511dac498c5263549d25281d4a10129584b1952d61518c9467051d29482b520cd494b530aa121e848da128084b5a12f6870b21d948aa262ac98abc62c1d909c24b4b9334a4daa ++
      wordBlock 18 51 0x9b1e29474a55929a24c54b316ad1666499d526c94a0d548735232948f25240949125244d494a5264949aa5344a12448491a126484a1a12ae84b52135c84d92139484eb21a6486b5a1b648887622f588d8223a08a9822c85908ae4ac8932224cab250b894a82540095a8256b0962e25b589716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible25Modes.m1003.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x49bc527494a07528704a4612c604b5852da5519c146ca51bc9474a520ad483352101494b536a9901e646b19880662a19910669919b5c66e91a01d680d5a1a56a981aa896ad65aba1700adc033702adc1aa72201c992726a9ca8b72d2e901ea40ba911ea51029500a71929cd4a8076a075a8476a460a91c2a4c9a9402a518ab696c033b11c2ccca ++
      wordBlock 18 41 0x12701460b9462a534499066661199a44669d1c0727210dc8727244dca70729ce9446a56b29c44a8466a48da93d6a505a9466a51dab2b6ad1db01cac1abb10aecd02458b9167645b59181e464411c2c475711d64476511dac498c52635⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible25Modes.m1003.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 60 0x958425a5096b429180a560295910bc8448811320454b12348495b1264849aa848ba128084b5a1a1c86d721c2c872b21d94876b22235889822a198aa262c1d8b2b62da5908ce427090a024a1b928ce4a8b92d2e4c2a9332a902ea41da90d6a447a9440a52a29500a71929daca80d6a11da9182a4c9ab696c02bb00cec073b03cac4a8b1322ccca ++
      wordBlock 18 43 0x24b930620048881264e128686b5a1b6486e921d6488bd62a318aa062a888b2364af2932ae90aea46b29446a8466a485a9236a505a9476c0abb06aec503b340acd1304bd8139404e9015a8063581910066402260089c022f008d8023a5093c42549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible25Modes.m1003.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 60 0x68075a03568695a8806a981aa896ad65c1aa706adc840721c1c880722a1c992726a9ca8b72d2e901ea40ba90d6a51029500a71929cd4a74429daca8076a075a8476a460a9326a4f1a9402ac65ab696c033b03cac470b1222c4c8b1402cd12c407b102ec447b115cc4c43135cc4d9316d6c5c5b2035c8a032300c8d832689d00cf4280d0c0346ca ++
      wordBlock 18 26 0xa9416a51dab6b6c503b30aecd02c49131266c49db12acc4abb16f6c98d72681d08cf4302d0c0f46326407990ae646b19840662019990669919b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible25Modes.m1003.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 60 0x969425ad0a4602958109c042f211320454b116a048ca12348494b1264849aa8487a122e84a0212d684bda1a1c8687a1c2c872a21d94876b22235889822a198ab262af18b0762da5908ce42809286e4a8b92b2a4b4b930ae4cca9334a4daac407b102ec42bb1300c4d731364c5b5b1710c5c5b201dc80d72159c8c632689c9bc72761d00af4712 ++
      wordBlock 18 33 0x499386e921c648aa064af2932af1116c499b16aec81d74073d022f4303d1c0812d604bd8136404e5013a4052a015a8056b018d606440191806640226008bc023a00932424f1095242561⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible25Modes.m1003.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 60 0xd03cb4113d0c0c942e256a09a1c268789ba429074a42d290d4a50029694a6f12a864ab192ae84c42b31220c500318c8c6ca31c48c79231ea8ca3332c6ccb4b458b916d6460791840464411958470b11c64475711d6449d25281d4a10129594b0752da5518c946ca520ad4840530ab10aec45731280c4aa31310c4d731364c5b5b2260c89c34270 ++
      wordBlock 18 32 0x2541928f129234aa8931320ca8832c0d1c1c499d528355210d4873523c9494a5264949aa5352d4d92c42b310d6c499b1286c4abb1306c81d720f5c84672161c9a07268dd01cf408b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible25Modes.m1003.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 60 0x35e44d7943686cda3336c0cdb1b36e50dba439234e505396b4e6ca39e48eb4c3ad70eba44d8b936364d91936664d9d937494e4093c2a4f1893d614f58956d15644d595b575915d9459b29674c5a10969025a469695a5b0b56d4c5b57232668ca1a3b618f68a527494a1252f49686e5a3396a065ac99734662449ab326b4c9b0766c2d9b2b66cd2 ++
      wordBlock 18 48 0x2dbd8d68939334e5a53ac0936324f4093d125652d59935758d66d25b0b16da55b6b632d68cd9a3cd194a0e53a4968665b4b96d6e5b6396d92621d98d926a449a9926c2c9b3366d929b694b4812d2a4b5012d6a4b62e2d8d8b7922de88bb612ee88d4813540cd6d135bc4d711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible25Modes.m1003.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1138 : BetaIrreducible25Modes.m1138.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span1003 : BetaIrreducible25Modes.m1003.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22))))


end Seven.GateBits.BetaIrreducible25Rows4
