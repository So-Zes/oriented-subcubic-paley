module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible17Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible17Rows6

def input0 : Chunk := ⟨347,
      wordBlock 15 60 0xae65aa8d836307362bce869d45bb4e76b2ed79dcd501ea06946aea16546cb8d974a6ecae15cc5418d1b3ba36326e996e8add1eca0daa1b54592332636506d222931d274a6074c175af30746156c6add31bba3aa0b74570af6283c60b8d831b1e711ce98d9d2d31db19b635b2a7688ed60 ++
      wordBlock 15 6 0x3059e70a66c0d61699ad3a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible17Modes.m1795.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨348,
      wordBlock 15 60 0x62b2c5798d539857326e66a839d132a26b46aea16546cb85771b2ecadda2bb478a831ba67516c6add3b6166ca0d947b54193a34466910d2a5e31d274a60b5c46c82d915b2359223254e883d234c6adc21b995a233446ae31dd10c157846708d615ec60b8d83388e74e6f2bb2af6b06d63 ++
      wordBlock 15 12 0x78a94e95c29d1aabb559ac5aa73d60ae6b606accab119⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible17Modes.m1795.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨349,
      wordBlock 15 60 0xa7454e8eb845735af2ba51b4a86aa3d6b8c1b1839b15e7334e879d45bb5ea05940d28d5d529c06b88cb151b6356e90dd3add1b4a9a48d498e981d711b08d646b254e505ca9da46b4af6b5ed6c6c1d1854b1ab708ce98ddd1d119aa0b82a7055e159c5078d831b1e688ce239d39bcada63 ++
      wordBlock 15 7 0x14cc29c1e95676b982ce9335332⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible17Modes.m1795.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 15 60 0x290a52a4ad5160e2d9c5c4cba6178c343a6d8cdcd26334ee8a40d48d294352b8b0556172cd15aa2b656123427485e3288e5714b63974530566174ce99b2a488c9429385481c9339281a543908d2318ecaab638d9c50acd8d1ba24ce89d3140f42359953334491a93034856911a40f4885 ++
      wordBlock 15 16 0x25424ac5285252a90a92170a46a91384cc4e112a0c8c233348dd2274c74c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible17Modes.m1797.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 15 60 0x4a109616428495c310a6614ed5230346e8ad70a4294882c1c5b38ba6178c343a6a20d8c1b4c371898cd3ba290352b8a6556282d10848d09d2171436394c12a826174c609951338a6d1122325e490392d64815908d2358cca9d1046c6a98226746ce2b58a07a1794a8826064e892a6481e ++
      wordBlock 15 18 0xd4ea52a90b852a0b099b5c3738984d389a7535230a54d66b4a0d944b33a89c2240d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible17Modes.m1797.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 15 60 0x3334ad862174446285c5214a4414a92b0a5b44bc6179436b26e30dcd26f24ea29dd148d2c1558a0b4416a8ad615b59091a130427485410b1a5714b59982b30ba6304ca099d336566d14dac250a4bc89811385481c91b0e884488899c56b0d8d274c52b308d6142c2f2246a4e8922348d1 ++
      wordBlock 15 16 0x256294aa42e440d2f14a4096132d54244c4e11206a5024a832112461499a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible17Modes.m1797.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 15 60 0x2b0a56a8b0717132e985e30d119ace36b29b39368a6f24ea29dd13caa943582ab1996362cd15aa2b6556d12dac94472a665714b5996c72e8a674cdac4a06952e40a902b2234640ce159d953b4480d550f2b4c56b2ad8e015c03581e510ae36715032c6a5e54d0f1ba24e98b0ad6b1ccd1 ++
      wordBlock 15 17 0x4a5c4a1494a8b469a99584cb44e506ca6698d923088d5181d310a6614ccd211a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible17Modes.m1797.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 15 60 0x3846846a01740a8898d16b236b148529105338ac6160e2d105cc8ba6178c2f28688cd441ace36106d8cdd2a6334de49dd1428291052b8a6556332c6c5b59288e5304aa09847358e6d6240e902b265480f111a32206654ed6201e54c1007a07944ce8d111b393a62c2b5ac7287a615a54c ++
      wordBlock 15 19 0x42a0cc2213280e113a8b09978a582cb099689ca0d481a94224224850205c46a8c0e9985⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible17Modes.m1797.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨9,
      wordBlock 15 60 0x913042a488c181d330a80ce019c0f189d25630b0716882d9c5c20d441ace36986d64dc61ba54d9c9d453caa8505220a57160aad515ac329825504b4c96b3365522225034a87205481599103b2a856550f2a6056b300ae054c6358d111b44ad616352f2a687931aca1e959d3345215a54c ++
      wordBlock 15 15 0x6610cce211880e0584d6132da5941b28966134ce69b4a95064224850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible17Modes.m1797.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x4a049506461102e226446a8ccd20f24234ae8a017442e888d1318a84158c2d105b44b841a0e36986d64dc626504de49c413caa951582ab0b96332d6195c52d3260acce9481c96b24ac901e3b2a807950f401e81e5122226746358d111b38ad616352e205e554acca1e99533345223254c ++
      wordBlock 15 16 0x2d6294a88541881313266120384098351a6a654812c26941b28965334ae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible17Modes.m1797.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨11,
      wordBlock 15 60 0x22b26074c42999a40e0ae8a22344c689d25614ad5160e2d105b44b9926f24e209d2d3caa91a582ab08e511cae296c7308e6714d639b449039281a5434a97205640ec995203c40ac88d1903332a70ad00f215956c7007a015c0a981e5133a31ac6888d9d1b44b1a97103744b0ad6b1a446 ++
      wordBlock 15 10 0x20374468213284ca03816134a10950646110a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible17Modes.m1797.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨12,
      wordBlock 15 60 0x99cc950642248c2215244acccd2033806703c6274c6338de25630b1996882d9c5b44b84179436b26e30dcd260e4ca09b393ba28d15234a545611ac6c5b59288e5714cd69ac736b1222250391032564815a159543cad8e015c0a98857122234415032b586878dd1274c943d2b39215c8d1 ++
      wordBlock 15 18 0x203416b14a546204c4c998480e05204b0996165328b0596132d135aa9299a6334c6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible17Modes.m1797.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨13,
      wordBlock 15 60 0x918444c88d5181d310a666900ea11a89d31b28a5495852b185c4cd119a8836106d64db1a6f24f2aa1414a1a951582ab08d6d14a2394c12a825714b4c99c5358e6d125034b5920564acc9952056640ce159da2406aa9815b1c02b806b03ca242c6f22a0658d4bca9ba252b32a21215a54c ++
      wordBlock 15 12 0x4a552170c4c99842c16584cb46a732941a95064224850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible17Modes.m1797.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0x25e32308854999a3846744d0d62266541ca99a03a1485341c6d6548d294352b8a655611adac858d288e546cae29745335a6b1cdac250a4e149d2a5434a97205642348c691ad265480f103523586078cca9c2b403c80d503a2159446aad8e015c0358152540cd8d2c2b959c48d5215c81e ++
      wordBlock 15 13 0x12a125629429295109933088d04ac52c16584d0a86506ca66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible17Modes.m1797.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0x2708942242848c222646669079211a42e8ad722d614882b0a5630d441b8c5286b0556882da285410ad65304b4c9ac7368a6d61285270a4e952d64815908d231a46b4995203c40ac88d11ac303c640cc8819953856768900f202b446a8981530401e805700d60792c2b5ac72a2091aa54c ++
      wordBlock 15 7 0x12171099406c584d283651292a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible17Modes.m1797.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨23,
      wordBlock 15 60 0x90892140c0ea30346868dd1507407481e30564a4415082b186838d671b1836b26e954caac1558a0b44215042b585e3283a511ca60953331826544dac24464a149d2c815932a40788159910332a744100f202b406a81d10aca23546c6a9815a6402b806b1220ad64285943d2b3891aa54c ++
      wordBlock 15 12 0x256243c4cce234180d9283657092a025e24e112842585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible17Modes.m1797.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨24,
      wordBlock 15 60 0x215244c88d5199a40bc83c908d2361805d13a62a6158c36986e31468a951585cb1416882da2858d0bc65714b4c96b32e8a6174c609951335a6714da2250a4e149d2a5ac908d22064ac901e22346078c88191a3a20768900f203556b300d605495ac3744a11a11aca1e959c48d52a6481e ++
      wordBlock 15 16 0x25424ac5295485c3132661109915825334b0596134a2594cc94092a0c8c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible17Modes.m1797.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨25,
      wordBlock 15 60 0x23546615019a07041e48469119a27082b25614ad51a8836b2a055481a94358a0b4416d1426086c72876511ca6095412b8a5accb63985d318266b4ce29b44488c919a5034a97211a4634995203c40ac88d181e32206468cca9d103b4480790aca36354c0ad66015c0a981e510ad215c885 ++
      wordBlock 15 17 0x12b12132604d099234180e05234ac6ac16584d283495025aa918440cc8549132⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible17Modes.m1797.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨26,
      wordBlock 15 60 0x25e294092a0c8c222b26344cca203344668c0d5d1407481e313a4a54954c2b186a20db1a8d15234a50d4a8adac8467288e5304ae29745358c9119233908d220644cc8c6203c46b0c0f1c2b3b588079015a07442b289811b1aa605699007a015c0a989526c68dd1295958572a212a648d1 ++
      wordBlock 15 14 0x958c85c30266264ca8998440d0560960b2c26858331b094092a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible17Modes.m1797.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨27,
      wordBlock 15 60 0x203a6074cac999a403a8dd203a14882b18688cdac9b6337186e69468a91a52a2b1416882d95943b29825504aca95c52d325b1cba298c132826d61285274a9111281a5434b5920564ac91ac32066654e881d95406a81d111aa26054c0ad6601ac48828566e894acc285246a90ad2a648d1 ++
      wordBlock 15 12 0x4a552170854189932a30912506cae12540950642248c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible17Modes.m1797.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨49,
      wordBlock 15 60 0x6b154ad6970d385d0bda31b4aa5a23d82bb0b995ab42b6b0af19a91ad266a58d4bc6b89d85eca57a07b489e943d51aea35db1bb9ab8cd73a6ecae6cece279dd1ba63794b5956e8b668ed61648cca15a2334856953491a981d846b2079217281e885d206e655dd15cd1ce98d9d2d8d6ca9 ++
      wordBlock 15 8 0x6ea6ddcedc6db9dd9cdb3b9a95b543⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible17Modes.m1797.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨50,
      wordBlock 15 60 0xb43b6e336176cd6d9c4cc0dac2bc507950f6aa9d15713b0bd66572816918d2b9ad71c0f385070bcee32a8455acb8a1735b3676713cee8dd31bca5b08b631b2a192333a2690ad221ad65246a4e94bca981d674ad9d611ac81e485c9119533442e903d511ad31c42ba60ba218d8db3a6d10 ++
      wordBlock 15 15 0xdd4dbb9db9dd9dcd62a998685ed131a31b4aa3b5c773b76a9b19b656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible17Modes.m1797.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨52,
      wordBlock 15 60 0xb719b38b6aa32b56b0b4b1a9815844b205a20754cba9976b2ee6aa8455acb8d973a6ed66235c56b8dd33796732cea2dd31bca5acab745b283668ed61648cc981942b446690ad221a54b5ac7b2b491a93052f2ace95bcac68e488d235a5675acbba2b8c17346e886285ce98d9d2d8d6ca9 ++
      wordBlock 15 9 0x6ceea56b4e16cca694476c37159ba8b78a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible17Modes.m1797.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨56,
      wordBlock 15 60 0x6b0ad6aac89e48dd286c0ad8cd399a74ccea35da63b5976c6ee6a895d42baa5770aee365ca9b9c573a6e89dd95bb5982d70796132cc6b9ad736766d1cde59dd1b46b74cb4bd6e8b668ed13690af2a5ed156d1b2079217281e885d207a46b5a63885732b43caa81b6746f2b6b3ad8d6d63 ++
      wordBlock 15 13 0x3773b73bb3b9d52e70b6cacde2ad2e5ae1b617b0576956d54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible17Modes.m1797.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨57,
      wordBlock 15 60 0xb719b35b6aa34a86b0af1b2ccae4a8ca11a573550305e6234c669c223850730aed8ddd2d070a265540aa845c6cb9ad744ee95ddacc03d83cb36766f2ce659dd1b28374cb4bd6a22d8435ac7b595c43242e488d10bad31c42b99574c0ea22879511aa88d533b388674c6ce8da22d676d63 ++
      wordBlock 15 14 0x1ba9eceec98d44a289851aabb298263058670bcee6d8cdbc55b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible17Modes.m1797.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨58,
      wordBlock 15 60 0xade394af48c6aa0d630c565c223850730ae979d4cbaa076b2ee31dd2d0e9a1e344aea15d46ca9d3719aecae099cc6b9ad7368e74b6c6ad941b3836b56e21687ad845b18d9a3b585a42b4a96b595c42c886485c911940f2a66885d221aa21ccaba60aa077347054e159cd10da21bcadace ++
      wordBlock 15 22 0x2dcee95460b0e6728985133b8ad739b04c60b0c1e384cf378e70b6cacdd46d70db8cd82bb295aa63585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible17Modes.m1797.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨59,
      wordBlock 15 60 0xc903933b2816881d205aa6582f30706334e111c40b899751aed31dacbb9aa26553a6a8155acb9d3765700f60a8c1e584cb31ae6b5cd9d9b473796732cea2d8d5b3836b56e21697add16cd1dac2d119ad65710c91192a72a6691ad2b3ac69dd1511aa88d533ae68e6886d10de56d675b1a ++
      wordBlock 15 21 0x5b9d6a05931b4226944d2a8c1a1c2e3b61a25144c2a945c2eb8dd82c1bc55ae1d82bb295aa65902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible17Modes.m1797.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨60,
      wordBlock 15 60 0xb32b942182f31597334ea35db1d05ea15343a6895d132a85753a6a95dd13bb2b768b01ae0b5c1e598d735ae6d1cde59ccb3a5b6356ca0d9c2d655ba2d857b4ada2334a9ad9d5bcab886485c91192a7281e885d207a46b58d3885732aee8a88d5446a99d540f054e159cd119c41bcaed63 ++
      wordBlock 15 17 0x3773b71b6e758345130a3558263385b6566e96de2ad85ece26b0af6aab385708⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible17Modes.m1797.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨61,
      wordBlock 15 60 0xb2059207440e8d1d205a54750f31597088e205cacb9947334e979d333a9976b2ed8ddcd5070a1d343c6895d4caaa1154aee15dc66b8d9735ae89ddacc0579b3b3ba36506e98de31bca5a1eb4bd6e8b695b4a96b595c432446503d235a565dd15503c1539a23388674c6ce96b3ad8d6d63 ++
      wordBlock 15 19 0x1b05b422305860d144c2e2b5d94c13182c3378e70b6c66d959ba8dae1b617b35b6aa5708⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible17Modes.m1797.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨62,
      wordBlock 15 60 0xb089a3474a1eaa06334e111c2839597532ed31db1bb9aa06b44ae899546ca95353a6a84552bab59738ae89dd95c16b83cb31ae68dcde59c4f399674b6c6adad6d655b08b745b44f695b4856952f68ab795910c90b9223281e54cd10ba40f4acea88732ae981d4450f2aa06de56d8d6d63 ++
      wordBlock 15 15 0xddcda34695470b0e971d52b78ab4b96b86dc66c15da54d111ac2b58c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible17Modes.m1797.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

theorem span1795 : AlphaIrreducible17Modes.m1795.Ranked models[1]! AlphaPrefixes.p311 133 136 :=
  ((ModeRow.Ranked.leaf (j:=133) (ids:=AlphaPrefixes.p311) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=134) (ids:=AlphaPrefixes.p311) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=135) (ids:=AlphaPrefixes.p311) input2 (by decide +kernel) h2)))

theorem span1797 : AlphaIrreducible17Modes.m1797.Ranked models[1]! AlphaPrefixes.p32 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible17Rows6
