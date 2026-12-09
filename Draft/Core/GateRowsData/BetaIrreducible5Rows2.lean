module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible5Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible5Rows2

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x95a465ad999b3a6c95ae40ee6ceba36aed220ce9034c10d3a438c20e608534414dd053841550458d21650c595316648634418e10654919614658d1a308695b1a60a32268ca0232e68ea863ae18f2b6528094bda6ac9ac1bab0eead102b4e9ad402bce2b41dad0f6b5402dd12983783943156163a239481a5c15ac4aee44814ed2bd22972566206 ++
      wordBlock 18 60 0xb6462509d16d7236f1adbc6d05eb595ae12bb94a037b28c0ce501d15d446b8c9b3aab840ae30ad840b6442e840ba402e903bb152ec6c15636340597096660eac4ceb320b437ad448b81bae0ee15b4463a4196b46b4c95b466c2d9b2b6b076ac3dad6d1b5bc6d903ba40aec640d61458c21a50e52b09a82eb528b94203b631765466ce8c0ae5035 ++
      wordBlock 18 1 0x230b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible5Modes.m2610.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x6c1b9b1ad6e101b8806e609ba646ee91d07676101d88076649e19d7a101e8807a609e99a7a971ea897ae31eb9cac3bab440ad3a6b500af192bce2af4aad0f6b44ced440b5306dc54b734ae11bb9102e4c9cc2b73280ccd935173d4a035300d4dd356b1d5d47609dd8c036344d9c2b674977256e64ecec8dd0b5ac4aee448ccc81ea4caf48b5691 ++
      wordBlock 18 60 0xb491ad2f6b5b5ae903bb3ab3485cddc75541da40f695bdad2db1b574675d585b437ae06eb83bae2c6cc4cf3173ce50f509dd85adb0766c919b2666d2a5b99276e91e0ad786b6b076ac3dad11bb49d2d4c9b5b46d903bb44b3749ced87511bd456f60add8d936485da46b6b4c7a262b468d4cc1d48576931dd95b891ae6cebb48b3691ce40f3b63 ++
      wordBlock 18 13 0x1e4a8ac9c35918b417b30b5d84adb4856f695d24676e71e38479616b8c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible5Modes.m2610.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x19b3a302b940d6569196b66601e99b3b3691ced8c33a40d30434e90d50435ad0e308398214bd853441530455411650c595316648634418e1065491963468c21a60a32268cb1a32e68eb863ce28f3aa52809ab273280ccc035300d4d135374d5d47609dd856f6280d8c03670a156163a239481a5c1598b1b3320d42d468da8c81b5691972566206 ++
      wordBlock 18 58 0x992a35918983b85b5c1b6b236f6d6d73612b0ed2c6d6c94076602e19e286b8c95b5a64889b3ab3485cd4033732d54035541d922365008d0165c2598b9a660ecc4cf3173d6243616bd9a4432f61552463a41ad3256d195bc65a899b2b66cd2cdc4b60add92176712dad3035851950632a08f0963ca594ac26a0bcca8353300ed8c5d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible5Modes.m2610.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x36c8cdd9538079302b4d93950355807962465b5b33569cda473903d5214b5002d6b4d50039034e50039614e58d39c28e78a3ae3138404f0b53c6455d4557715604d5840571515d545a06d68405a56f3280ccc033364d44cf5280d4c035344d5ac75751d8a036300d9a24b803346d73b2335614e60e4e50d3d6cccc815803d5a44bb2335015664e ++
      wordBlock 18 60 0xd6d675b5c394a330b5ccac3612bdac2cd01d4c0cd501d580b8db9c3a66952465b1b3370acddc76480dad2ce8034e54d6616cc4cf3173d427758902d8d8b7922f688da1b36e90e7923a408e91a4ed855749575916b4c5b0b56d64cdd273b61d446f515bd5d2760adda46b6b4cdad70b5282d614eb0b4f0955616d4ac353302dec8b9032f488d035 ++
      wordBlock 18 3 0x1505e3b4a93173⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible5Modes.m2610.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x31c28c73231e28cb0b45959181b4614118584656d1c2d471b11d54498d9267649dc528584a56d2c254b1914636519d94c2d8686e1cad888da22a088ac222f68a86e2a998aa862ae18b29642b090bda4a0b92a264c2d932b64cea255a4969126b6527b24a3692d22929324d6c2ac8ccb8c45d45464e872562ce231ec91d6c8ab64a7b2535b21ad9 ++
      wordBlock 18 60 0x8688e2a5c26d84a6ca49b294d9486d864d94294a0a58d52161495384ac212e6253a49b2329c28a78a49939299a531514d5486a861ae190dd24c9525b589ba4471911dac49d252da5876521dac92d2e4cd22ae70c40d4604d4771873aa222629014a6f22ab6547b25200d4dac8481a1b59254a095ad25858971226c6c9b9c2ac6cc508314a0c5ad ++
      wordBlock 18 4 0x29838c6b1474a94c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible5Modes.m1152.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x705adc890a52a6a1b5a9122ada24585916564606d1850461611c2d471511c6c498d9281b4a161295b4b0952d64518d991ad66161999266971a076682d5a19d6a261aa996aa85c0ad72a26905ea43ba9468a71529cd2a744aa0f6a846ec12bb1422c528b34a928da4b4891751531b19a996a669c1b5a53a6a0deb31b11d6c6624290de72932ad22 ++
      wordBlock 18 60 0x498394c15a44cd26ca4644d47325254d902b6644da033680d9c035700d9c98272c2e9daab00d6c48d4600d264e4a00d4d54645ae9c95b06d6cc5446441274951b2946f2640799ba46aa25ab6172649cb4ba71929d94a76b2a4c9ab696c500b334acd12b36a9181351dc5919d68179c0b5a44ae9d2aa84cec0ee4a4692da251ec94803536b19b59 ++
      wordBlock 18 3 0x1903366c8e9da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible5Modes.m1152.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0xa468427411122120686d661d6c8b68a4274a52a6a448056b4195b08d90295b1152445ad872b6223688a8222b08a86e2a998aa862ca590bda4a0b92a264c2d932b64ceaa43ba911ba51a29c54a71b29cd2a81daac64b03dac12bb1326c508b14a243b4935b018da0a668437486a662ce2a53a6a0deb31b22ad9a437ac448055a428da10ed2ad22 ++
      wordBlock 18 60 0x8688e4c1504c80134404e1018500644c227409634289810cc0448d1254c49828489a12b084b1a12e68899aa0b5ab296c48d0a308438486a861ae188ed24206932569c95b315013a40898025491264a128086d721d9488a02428092d2e4cd2a80d6a4c9ab696c02bb00cec440b334acd120654c22e6116362226a44ae9d2aa817aa133052a42569 ++
      wordBlock 18 1 0x2a488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible5Modes.m1152.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x72d32a1b5a9122ada2b36b31320c5b4726f26417991ad66141999266971a07668275a0b568675a8986a991aaa1706b6906ea43ba911ba51a29cd2a83dac076b03dac12bb1326c508b34ab115bc846f215bc8a832364c9ac740add05cf4330d1d259a996a669c1b572e32a0deab38acc6cc45af1751c9cc99890a437ac448c8c81ca4cab48b1691 ++
      wordBlock 18 60 0x6644da0336ad72901da40ae9daab00dac48dc806f201ec899b402ed00d746f1645ad91b56a60a94c1b037ac1b5c837b216bd0d11902e669919b5c66e91c99272d2e9c64a7652a4c9ab696c02bb00ceccd2b344acdaac407b102ec4d932035c9a2726f1c9d27471268179aa5c701b9c0b5a44ae9d2aa817aa133c4277112bd02d746b166d65c890 ++
      wordBlock 18 1 0x1902d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible5Modes.m1152.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0xc44af217304ed014a908c80291a109d044488481a1b598b68a427492d3310ded09d015ad06348195b08bd8236408e9042f61152445ad8686e1c2d872b6223688ac22a1b8aa662aa19282e4c2d932b7111bc5c4b209dc846f22a0c8d9326b1d04af42b0d1c2b4732d1d264d6c053a4299a115a61a99c45af27328ab6415690a36843b486b671691 ++
      wordBlock 18 58 0x935521a2393057205e9365012e60614019130a1602898114204528871521c6c8899b102bc417b106ec595b201ed00d428c20a608438486a861ae18881a420692e324c6c93257270ad1938136404e9024c90952448d21264a1d94889c2427092d2e4cd2936ab101ec4d9316d6c8c032689d00af46ca0654c22e6116361cea8889b109d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible5Modes.m1152.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x25858971226c6c9b9c298d8ab1b310b4c508314a0c5ad318d8c73231e28cb0b45959181b4614118584656d1c2d471511c6c475512636499d927714a06d28584b0952c64518d94749c42b7111bc456f209dc82d7211bc8a8322b0c8d9326b1d05cf4330d1a27470a255a4969126b6528da29cc8cb8c45d47116bd0dd11d6cc8c83416b535b31691 ++
      wordBlock 18 59 0x312602688ca60e474a94c15c817b222629b294d94294a0aaa131234c4a95254f2266253a49b2329e29264e4a6692ce2531514d54c9c28950026e90ab6131220c7924719127494a1012da5c4d9316d6c9a272749d1bc8ab9c310351813c44af40b5d1ac494a929014aad945b45291a4b68947b25200d4dacc437b16d1c9bcb4274250b495ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible5Modes.m1152.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span2610 : BetaIrreducible5Modes.m2610.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span1152 : BetaIrreducible5Modes.m1152.Ranked models[3]! BetaPrefixes.p33 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible5Rows2
