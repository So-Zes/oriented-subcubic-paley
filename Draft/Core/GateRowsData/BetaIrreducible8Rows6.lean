module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows6

def input0 : Chunk := ⟨49,
      wordBlock 18 60 0x86d6e981eb30b6a86612326ac1db232ac8f20a46044c9116b622f68ad662b6191bca4b4baa462c6cab32a015108587a1a2b931c29513a9c62a860ab0d4135c04eb024f10969428f110ea848ca123c849aa84aa212d6888762af18b0764c88a5462a460a91c015ac0635823a50a564454b90bca4a88a7442ac6010b2a1aa890a2242ca928aecc70 ++
      wordBlock 18 1 0x2c8c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3054.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨50,
      wordBlock 18 60 0xa8696a41da91daccc9056b416d6064401918076b029181132445ad11b2846f2136aa16d686d72201d883c62a608ad662b618b5864488912a24ca9936aa901ea40ba9d12a8076a076a9bc6ac64b01dac4a805654175c06eb027598587a261da544ea860ab1d024f10969428f11252e9518a91c2c470b3328454b92a2014d686aa24cf2ab3c6ccf2 ++
      wordBlock 18 13 0x2408d842b621598ad9240a9902b640f6b32a4155b1232610d687572951b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3054.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨51,
      wordBlock 18 60 0xabc6a318ab46c1b5c0765029180b694427011bc84aca86d721cad8734a22f6900ce40f292b264ca9932b6911aa446e98d6a734a9d13a8076a11ba8982a670ab192c02bb19c01bac09d644baa8587a1bac92aa64baaa9c62a860ab1d043aa123c8494b126aa121e84aa212d68b07418d692b2ac0f20a69442ca8b3c6428890b2a4cf2ab3c6ccf2 ++
      wordBlock 18 5 0x2ba412b2610ad8ad9028f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3054.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨52,
      wordBlock 18 60 0x84572a2660abc6ad1b0665423640b69444c9852a21b5c872b622f6903ca42f6a40ba91aca744a9d13a81d2a076a846ea918b01dacc2bb36a8151006eb042ce90d2ea860ab0d6cc3304b58135c04e5013ac093c425590a3c448f21252c49aa848ba12d68b0764a339332a90d6a9182a4f1b032accca1152e1a1e908ce4a88930ac29a586aa24aa8 ++
      wordBlock 18 2 0xa8c6c4ace⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3054.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨53,
      wordBlock 18 60 0x84d72a066109c045ad11bc84aca12d2e1b5c88bda2b5991bca901ea40ba911ba46b29cd2a81d2a076a83daa11ba9bc6ada5b00aec076b32a0151006eb0275910b384baa90a36434b92aa412d604eb025a584aa212d686b5a221d8b076422b92bca90d6a5462a460a91c2ccca8687a1ca8888d64ca8a7442ac6005650434b8b3c64cf2ab1c2acf1 ++
      wordBlock 18 8 0xac6c2ba412b26115ca80781518094604af2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3054.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨54,
      wordBlock 18 60 0x885662364902a640ad0946210d684d7240caa919819951132445ad85b5a20f188e962da5903ca901ea40ba911ba5b5a9daca8076a035a846ea6f1b01dacc2b09d64296310a22161e89876428d0557024f10956448ca123c8494b84aa29518a9182a470b032ac470b332815ac08e961ca8a7442ac600535815940a6964288933caac70b31c2ccf2 ++
      wordBlock 18 3 0x2115b0644c291b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3054.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨55,
      wordBlock 18 60 0xb232ac8f2056b426f10a46044c9116b44b4b850ba1b5c883c622f691a224b4ba407a902ea446e9710a635aa01da81d2a076a846ea260a99c2a918b00aec076b09c2c4c9b133ac670056541bac09d64286089876a86004e5013ac093c425590958443aa1232848f2126aa121e84aa212d686b5a422b928cc42f28687a42f20535842ca90a2242ca ++
      wordBlock 18 12 0xac6ea81e8ad92c4a9062a028f684d724af6a8696a318a9076a435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3054.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨98,
      wordBlock 18 60 0xa90d6a466a91daa5a5c435b1113c487b12d6c4c4f131bc8c6f408dd1aa7494b642b5915c666559b5c681d1a07668565aa646a999aba4701d9c0a9a446a911ba46b29d12a744ea076a846eada5b06aac4cec42b7111bc5b5b2035c83c72363d02b740f2d1a359194726aaa4f1b032b135cc858591ac706aaa0f1b03cb115cc8565a9a5a535b434b ++
      wordBlock 18 18 0xb12a74276d12b5a963a565742ce662b5a06670235c14b720adc83372235c8ad7252e9113a819aa1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3054.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨99,
      wordBlock 18 60 0xc435b131b66649a0766a999ada5701da911ba56b2a076a83daa11baa462c0f6b09c2c6cab1bcb101ec40bb111bc6d73215bc88d72363c8d934033d0bcb44a8d2d2d9594668b9a8666b1c1c288728adcc70a56529718a9c62a860b0b2b428d662a1a87072221c9aaa435a9518a7462a460a91c312a8c4c43135cd0aa346a8646b3115c6a1834288 ++
      wordBlock 18 6 0xd0339cdadb12b72b63a819aa5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3054.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨101,
      wordBlock 18 60 0xa919aa476c435b12d6d023746ad646b5999267651a01d681d9a159689c1ab596ae91c076702b69d12a7652a035a8982a918b03dac270b1326c6cab36ab101ec42b71b5cc80d72918cad8740add0bcb46706a199c28872aa6a718aa182ac74b0b2b42ca662a1a1a56a1c1c888726aa90d6c4c4316a8c8586a0f1c856746886a18294d6c5d734288 ++
      wordBlock 18 5 0x19d92c89db2b64a5656a1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3054.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨105,
      wordBlock 18 60 0x6a1d9c94ba546ea5a5c4b5b42ad660799d94676b1a9596ad85ada5709c1c4a8a56b296d6a7652a918b0bcac42bb1b2ac6f2c5b5b1918c88d72918cad672b61d0bcb46cad2d2d95946a199c288731c29513a9c62a860b0b2b1510c587b1aa8ca587428d662a1aa70721c1c888726aaa460a91c2a4f1a946312a8c4c43135cd1aa1a860a54434288 ++
      wordBlock 18 9 0x1995b736b6a6f6b16b6ccadc6c6f1b5bc8bdb2676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3054.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨106,
      wordBlock 18 60 0xd023591ad67651a01d681d9a159701d9c0a9702b5c1ad71221c4a872d2dcdaaa40ba96d6a734a9d94a76b2a01da81daa6f1b03dac42bb133ac6cac407b10adc64431918c6d732035c83c72635cac632b59cad8740a9d1a27468dd1bcb4b4b6a5869513ab1d3171ac6aa198a868695a870721c1c888a91c2a4f1c8586a0f16a1829510c5d732759 ++
      wordBlock 18 11 0x19d9271235c4adcad9340f67252e951ba8696a466a969710d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3054.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨108,
      wordBlock 18 60 0x64571999266655a0766a565aa666ad65ada5702b5cdaaa446e91aca744ea076a83daa11bab696c02bb06aac4c9b30af10adc52a31910c64632035c856f2364cac632b59cad8740add03cb4233d2a234b4ba544ea860ab0d71510c6aa198a866e51a870721c1c9aa729c290d6a9182a470a93c6c0ca646b1c1aab03cb115c66aa1a860a5443434b ++
      wordBlock 18 8 0x7052dc8ada869712d6c4c6f40cad222348a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3054.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨112,
      wordBlock 18 60 0x52b41dadd19db121ec48bb16adc8c6f494b08bd82da511326201d89bc6402b900ce40f292d2f111ac5b5b2035c8d8f2364c98d740a9d08cf4689d1a37474905654275910b384cf289877161e04b58135c04e5013ac0958448f21252c49aa8487a122e84b5a1ad68b076422b928ce4ccac4d732761908cf115c0535829a510d2e1a2e928af2759 ++
      wordBlock 18 1 0x231b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3054.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨113,
      wordBlock 18 60 0x8c602518c58bb2163d08ac1dac08bd82918109c044a8116b61b5c88e964688932b7101ec5b5b1918c856f2235c8d8f2918d00cf44a8d1bc815100a1824c35c5878135c04e5013ac0557025a51232848f284aa212d686b5a221d8b0764a33c4aa31310c4d7015ac08e9442f28687a2235908cf115cc5c43468810b2a1a2e90a224a2bc5c63434b ++
      wordBlock 18 1 0x32636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3054.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨114,
      wordBlock 18 60 0x4c40131808c602518c557318a8d22a01918076b02da51133845ad12d2e102e8807623a58a9824235c5b5b1910c88d72635ca4632b18d02b74270d12a3454bd1a27468dd1d274b4b0a182161e868ae261d90a364c35931c31510c587b261d04d7013ac0557024f10958425a584aa22af1928cf12a8c4c431318c4d73216108e961ca886aa24288 ++
      wordBlock 18 1 0x31913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3054.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨115,
      wordBlock 18 60 0x8c6216a886e53121ec48bb408d076b022f611326101e86d72201d880d62236908da46f2932a710adc64431b5cc80772635ca4634670d1a374749056541bac0a1802cf1133ca161e898764aa992ea812d60956425a510ea848f2126aa121e848ba12a884b5a4af29332b12a8c4c6316a8c85872761d0aa24aca0535a2cf1c5c63175cc9c634288 ++
      wordBlock 18 1 0x32236⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3054.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨116,
      wordBlock 18 60 0x8c602518c48bb162e089c022f60a4602da512d2c4daa85b5a1cad880762035888da402b92b27115bc5b5b1910c80d7215bca5672b18d12a3454bd19c346f2054404cf28587a1a2bc5443161ec6aa3296104b5824f10958443aa1232849aa8487a12a88b0764a33c4aa31310c4c6316a8d0aa018d60a564454b90bc8296190a2242ca928af2718 ++
      wordBlock 18 4 0x744e1b5bc98d81310⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3054.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨117,
      wordBlock 18 60 0xd22a01b5c076b022f608e9044c911bca101e852a21dac900ae4033910ae4ca9936ab111bc6443211bc8d9326f1ca4632959d08cf454bd1a24151006eb027590b3c442ce12ea84cf2c5443171aca5874aa804b58135c04eb024f10956428f18487a122e84b5a1ad6928ce4af293328454b8687a423392b2b115c868ba1aa88b3c64a2bc5d732759 ++
      wordBlock 18 4 0x6b582518c48bb1313⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3054.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨118,
      wordBlock 18 60 0xd252c195b076b02b59136aa1b5c88076203588e96403391b2a46f292a27111bc456f14a8c5c4b2035c88d72364c9bc72b61d00af4033d02b74270d1a2746f2d1d24151006eb027590b3c44baa133ca1bac92aa64baac5c6b428d04e5013ac0557048f21252e12a8888762c1dc4c431318d0aa015ac08e961ca8888d429a590a224c33c5d732759 ++
      wordBlock 18 9 0x2408dc644f191aca0772b64ca58c1518094602564⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3054.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨119,
      wordBlock 18 58 0x8c60251884e53122ec5573162e116b61a1b88bda23a5908d716d6c64432235ca4632b61d12a34670d1bcb4b4b05442428d930d64c70c587b2961d0a374aa804d70139404eb0155c093c425590958425a50a3c448ca848ba12a884b5a221d8b0764a33c4aa3135c0635823a510bca223592a224ca8c5c43468810b2a1aa8928af2718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3054.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨120,
      wordBlock 18 60 0x946210d686e52241dc58bb18a8d22a014a8076b02918112a044ce11bc84b4b136aa101e840ba1b5c876b2201d880d626358a98246ca932a7101ec5b5b1712c64431918c80772635d02a740add12a3454bd1a27468d056541bac09d642cf112ea84cf28535a161ec54432961093c425610969428f11252e4a880535a1aa88b3c64a2bc5d732759 ++
      wordBlock 18 7 0x3182b0546f482b0b6924035c644f4635⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3054.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨121,
      wordBlock 18 60 0xc48bb162ed252c1d94076b0227008bd82b590b6944270136aa1b5c880762035889822da5900ae403391bca4ac9c456f201dc9bc72918cad87402bd00cf40f2d19c346f2d1d24175c06eb029630b3c44cf28587a1bac92aa412d610ea848ca1252c49aa8487a122e84aa212d68b07712a8c4c4316a8c8c63414b0635b171010b2a2c3590a232718 ++
      wordBlock 18 9 0x2d1b902372636ca074131008c6216a886e53121e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3054.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨122,
      wordBlock 18 60 0x76b41ad6094604470c487b122ec4c4c14a806d7022f60ad642b610b69444a8113244daa88076402b900ce442bc42b7111bc64431918c856f2959cad87402bd00cf40add08cf4488d152c151010b384cf2c54431aa8ca58412d604d7013ac093c448ca123c849aa8487a122e84b5a1ad68b0764a33908ce4a880a694434b868ba1aa88b0d7434b ++
      wordBlock 18 3 0x3182d08c6f482b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3054.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨123,
      wordBlock 18 60 0xc48bb422b05e501dac0ad84427011bc84b4b88e971712c856f2235c8d9326f1d00cf4233d09c34689d1d24151006eb027590b3c442ce12ea84cf292aa64c35c5443171ad0a3412d604d70155c0969612d686b5a221d8b07642a8928ce4af2c4aa31318c4d732318c9d8423a58687a1ca8888d64233c45701594868ba4288928af175cc9d674288 ++
      wordBlock 18 2 0x94602564⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3054.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨124,
      wordBlock 18 60 0xca0774235d18d42318094621394052a01dac1133845ad136aa101e88076203588e96402b900ce40f2908d7115bc5b5b2235c98d7402bd00cf40a9d02b744a8d1a27468dd1d2427590a58c4cf28535a161e90a371510c587b261dd0a34135c04eb024f10956425a51232848f28887712a8c4c43135cc9d8423a5872a24ca80535829a58b0d64288 ++
      wordBlock 18 2 0xc644f191a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3054.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨125,
      wordBlock 18 58 0x8c6216a8d08ac22f61132445ad880762035908da46f292d2f1910c6d73211bc98d72918d00cf40add08cf4670d1bcb4749056541bac0a182261d04b58135c04e5013ac0956425610969443aa1232a121e84aa212d686b5b12a8c4c63135cc5aa32161c9d8746a810bca1a1e908cf115cc5c4014d610b2a428890b2a4a2bc5c632759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3054.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨140,
      wordBlock 18 59 0x34476c819b2666489d12364c52b744a9d19d949aac444b1113c4b5b1313d023496d644571195b485652da5519d94b4bc42b7111bc846f26f1d02a740add03cb4689d1a3494d62a694cc33468b929a550d2ca43529e95162e49d85482b520cd494b5352f135cc8584942e26878a635c4570961e268b8a61d328ad161e4987527594b0d72759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3054.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨141,
      wordBlock 18 60 0x51ea949aac444c9dac318d8c68832d2d2260489c126764b6954033509c14b4bc446f215bc88d74033d08cf4488d12a34670d1bcb4b4b29878ac35468b9434b528af1510d0a34951826e50a41d290d4a5a531ea9162e460b92870521c312a8c4c431318c5aa32318d052f42a8d1aa09a1e499c14670256509718268b8a718328ad2860531c31718 ++
      wordBlock 18 4 0xc999b2676d123744ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3054.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨142,
      wordBlock 18 60 0xd19db1513c5ab72518d023746a9274409dac29bc4c63532a21195b4898126764b6954270519d94749c42b714a8c88d72918cac6340a9d02b74488d12a3454bd1a27468d2b0d4caa8528af1510c6aa3428d258b8a5a529e94c433458b92870520ad4833521c1494bc4c431318c858742a8250b89b18298d4c42b25878a61d49d6528604a5854c70 ++
      wordBlock 18 4 0x51eb7266645e574076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3054.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3054 : BetaIrreducible8Modes.m3054.Ranked models[3]! BetaPrefixes.p331 27 57 :=
  (((((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows6
