module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows1

def input0 : Chunk := ⟨52,
      wordBlock 18 59 0x2ac851144e2085a618015180abc444708435a2c85b232824c90ad842da5136aa12f68ad662b61903ca902ea64429918a80d6a4c9b00aec42bb334acd13054401bac90d2e9046aa182ac35b040ec51304d70139404eb025591232848f2126aa121e848ba12d686b5a2c1d908ae4ccaa435aa470b032829591152e1a1e908cc29a586aa2ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3216.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 59 0x2500114401b94094602af112bcacc4011bc84aca88a162ac98ad662b618b586428091b2a46f2a407a902ea41da9c64a9bc6c02bb046ec6cab3348275912eaa228da411ac103b144012d604d7013ac0557025a584aa212d686b5a221d8abc62c1d92bca90d6a5462a460a9462ccca056b023a58687a4ca8ab1801594868ba2c3590a22ac70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3216.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 58 0x84d9220ad8856445108821425188435a135c8b21640cab310024c91264a12808765220f189bc640f290a024cd2a41da9c64a8076c02bb1102ccd209d64428888a36261da411ac10304d7013ac0557024f10958448ca123c849aa888764c88a435a9518a9182a470a9462c0cab332815ac872a2ac600535829a590a224cf2a535aac70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3216.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0xa8c62a41db232ac8f204d901918089c024c9096b4291812d2e128086d7226f1900ae403391a2246f292d2e902ea50ba9446a5c4298d6a8076a260a9326a918b00aec033b046c1bac09d64286088a229046a5c62a860b040c12d604d7013ac093c425590958425a51232848f2126aa12d686b5a4a33a93c442f290bc814d610b2a1a2e90a2294d6 ++
      wordBlock 18 9 0x4b03896941446064022159aa1022085a619a10d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3216.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0x68235a88d6a2b5c8337252e9066a519a9476a9076a5a5b044f122ec4b5b208dd044f4313d0c6d9a6666d71a1596a215ada5700cdc992736aa91aca511a96d6a9326a6f1ab696c11bb344f1364c5b5b1b5cc82b720f1c9a3726f1d03cb4303d2d2d904668215ca2ba411aac35b040f161e646519b94726aac0cab332b2161c9d85a9a5a535b434b ++
      wordBlock 18 16 0xab2371666d2c4da48d7244dc95b7364a9266a9236a5ada9b271266c4bdb1b64d244d9066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3216.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 60 0xc6d9310d666461a3a56b695c840a46b29daca9402c11bb0bcac6cab1bcb1364c6d732285c9a234033d08cf4280d0bcb44a8d2d2d90466565198666b1c1c288728adcc70a411aa718aa182c103b14431510c8a374103662a1c87072221c8a8726aa90d6a7462a460a91c312a8c4d732318d052d91acc45731710d1a219bac6a1829510ab1c31718 ++
      wordBlock 18 1 0x310f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3216.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 60 0xa96b74aca68236a0c9a8696a5a5c4359991867651a159686b5a8406ad85c84072649cdaaa7192a270a9326c2f2b1b2acd12c6d7320adc98d72b61d0bcb4302d1bcb471264119986668215c288a411a9718a71d2a718c82172288662a19b9468695a870721c1c888722a290d6b332b12a8c4c431318c5aa32161c9d86a0f1c85674688a535b4288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3216.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 60 0x6b695c4a872101c992732a295aca5c429c64a76b2a4c9a9402a670aa462c2f2b10aec440b140ec6cab1bcb1364c52a31918c6c632235c8a172959cad672b61d0a0342f2d0c0b454bd1bcb4712d2d2d959466199ac7070a21cc70a5c62a718aa182c2cab144f1aa8c8a372961d2aa1aa70721c1c8a8a7462a460a93c716a866aa1a860a54434288 ++
      wordBlock 18 5 0x19846676519dac68e95a959⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3216.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨106,
      wordBlock 18 60 0x676519dac68565a1ad6a101c48872101cdaaa540296d6a71929daca9326a6f1b10aec440b12a2c6cab334acd12c407b1910c64631b5cc80d720f1c9a372918ca5672b61d152f46cad1bcb4712d2d2d904666181a085a411a9c74b144f1510c6aa32085ca587471ad2aa19b9468695c87072221ca70a435a9518a93c5aa60a83c7215966aa1a860 ++
      wordBlock 18 5 0x31b64a419aa1a5a969710d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3216.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨108,
      wordBlock 18 60 0xc4593122ec4b59a81d6a565ada572649cdaaa46b29500a80d6a4c9a9402ada5b06aac440b12a2c503b344ecdaac4d931910c64632035c82b72918cad672b61d00af40f2d046f4233d12a1904666181a085a411aac35b040ec513c6aa32085ca5874aa8662a1a1a5721c1c888726a9ca70a435aa460a91c2c470d052d91acb03c9a860a5443434b ++
      wordBlock 18 3 0x1c14ba419aa1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3216.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨112,
      wordBlock 18 60 0x10c0f281dca217491389d66139486e53122ed08af494b093242da5126484b4b136aa101e840ba142e88076203589bc62cad900cf1364c98d72749d00af4033d03cb411bd2d2c1bac09d644cf28587a261dc587b2085d040c135c04e5013ac093c42561123c849aa8487a122e84b5a2c1dc858642330535829a510d2e4a2b930ce4cf2c9d67434b ++
      wordBlock 18 1 0x4313⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3216.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨113,
      wordBlock 18 56 0x94621b94c58bb2700d1c0814a8076b029180b69616d688a16402b900ce428091bca4b4bc4d9316d6c64431918ca4634033d08cf4303d12a346f2d1c481bac88a371510d040c12d604d70155c0969443aa1232848f286b5a221d8b0764a33c4aa3135cc5aa3414b056b018d6872a22235c5c40159410b2a1a2e90a224a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3216.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨114,
      wordBlock 18 54 0x8c602518064401d94076b024c909bc42da584a02201d880d64280c4d931910c64632035c88d72635c9d274300d12a027598587a228d898764c70c5443161ec6aa32085c8a37296104d70139404eb0256109694494b928cf1310c858415ac08e9429591152e1ca892a224ca8c856414d686aa24288928af4288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3216.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨115,
      wordBlock 18 55 0x3491286e53122ed1c0824c90ad644992136aa101e84a021dac8807620358b586428091a231910c80d72300c9d274302d1c481bac0a1802cf1133ca14d686eb2261d92eab2085c8a2012d6093c425590958425a510ea848f2126aa121e848ba12a884b5a4af2c4c6316a8c9d8642f292b2b17100535842ca90a231718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3216.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨116,
      wordBlock 18 55 0x2318d252c24c90b6944daa880d622808aa262b61900ae403390a031910c8c032959cad874033d056f4302d12a346f2d1c481510133ca161e88a231aa8c82172961d040c12d6093c4255910ea848ca123ca121e848ba4a33c4aa31310c4c632318d1aa0454b92a2317100a58442ca86aa22c3590a224a2b930cf1718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3216.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨117,
      wordBlock 18 56 0x9400451309462139404bd84aca136aa102e876b22a89900ae4033910ae4daac4d931910c9a272918cac634233d0c0f46f2d1c48151005d701bac09d642cf1133cb1510ca5874103d1c6812d604d7013ac093c425590958428f1848ba12d686b5a4af29332a1a1e908ce4a88c4570296186aa22cf192aa3175cc9d67434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3216.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨118,
      wordBlock 18 60 0xd244c25181332a1b948aa074702d252c46f2136aa201d8aa26402b900ce4280912a246ca9334b1364c88d726f1c9d272b61d00af415bd0a034300d1bcb471209d642cf112ea84cf286eb24baac54432085c8a34135c04e5013ac0557025a51232848f21252e12a8888762c1d92bca4c88c4aa32761d052c23a5872a222350565029a590a23175c ++
      wordBlock 18 1 0x3281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3216.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨119,
      wordBlock 18 58 0x94621394076b024c90b696128088e962a8990a031910c6c632235c8c032b61d0c0b4670d1bcb47128587a228d931c31510c8a37296104d7024f10958425a50a3c448ca1252c49aa848ba12d68abc62c1d928cf12a8c4c431318c5aa32318d0aa346a8056b018d60a56442f2872a2223592a20159410b2a1aa890a2242ca928af1718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3216.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨120,
      wordBlock 18 60 0x86e522a81c58bb18a8c6c401794064401d94076b02d6111b2846f212d2c4daa8407a102e852a21d94880762035883c626358aa2646ca9334b101ec40bb1910c98d7268dc9d272918cac632b61d122344a8d1c48175c06eb02cf112ea84cf28535a161e898771510ca587471a093c42559096962af1c858727611152e4a880535a1aa892aa3175c ++
      wordBlock 18 7 0x4503c640349031144c15180946210d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3216.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨121,
      wordBlock 18 60 0x86e522a81c48bb4702d252c1d94076b02da5126484daa876521dac88076226088a022a898ab262b598ad862d61900ae403390a0246ca91bca4cd2c64431b5cc8c032749ca4634033d046f4302d1c481bac133ca161e86eb24baad040c12d610ea848f28487a122e84aa212d692bcb12a8c4c4327610635842f2c5c4346880a69442ca90a23175c ++
      wordBlock 18 1 0x2318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3216.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨122,
      wordBlock 18 60 0x1144c1518c48bb18a8d0c6f494b093242b610b6944b4b136aa101e840ba201d880d62a898ab262da5910af1364c52a31910c6463201dc80d72959cad6740f2d08cf4303d152c151006eb04cf2c54432085ca587410304b58135c04e5013ac093c42559123c849aa8487a122e84b5a1ad68abc62c1d908ae4a338687a4a8886aa22c3592aa3434b ++
      wordBlock 18 2 0xc64034903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3216.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨123,
      wordBlock 18 59 0x251886e53470204bd8179411b2846f212d2c4daa900ae403390a0244a8c4c031364c88d72285c8c032689c9d274033d0a034303d1bcb471206eb02cf1133ca228dc5443410304d70139404eb0155c0969612a886b5a221d8abc62c1d928ce4af29332b12a8c4d73276108e961ca8888d64233056521a2e8b0d64288928af175cc9d67434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3216.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨124,
      wordBlock 18 60 0x1332a1394d0c43494b076b04daa8407a102e84a021d9488076203588e96403390a03101ec40bb1300c4d9316d6c82b72235c8c032635c9bc72749d00cf4300d12202759133ca14d68587a228d898771510c587b228dd040c135c04e5013ac0557024f1095642561123c8494b84aa24c88c9d87414b056b023a5872a24c2b0565029a590a234288 ++
      wordBlock 18 4 0xca0774913882142518⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3216.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨125,
      wordBlock 18 58 0x4c60231886e5013a4089c024c9096b6142e88076203588a02263589bc6403390a024b4bc64432300c98d72749ca4634033d08cf4303d1bcb471206eb028608587a2288d040c135c04e5024f10956425610969448ca84aa21ad6928cf12a8c4c43135cc5aa32161c9d87414b0635842f2908cf21590535842ca90a224a2bc5c63434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3216.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨140,
      wordBlock 18 60 0x5264b1676c9217248dc92b710464591916665232949aac82372685c9ab74113d0c4c91ac25b589ba4300cccdaa440b9167645b592da5500cd42335256d4daac5b5b1b5cc9a3726f1d03cb411bd0c0c94d62b0d4cc334a695434b528af4103258b89b9429074a5a529e95162e4a0d54d4bc85872761d052c942e26879281d258789a2e298752759 ++
      wordBlock 18 7 0x3144644e531066c591b1666449d91364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3216.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨141,
      wordBlock 18 58 0x29a23248dc411947aa526a89ba42b694c02b31a20c7924898122704a1014033521014b4bc52a32235c99c32688d046f4488d12a34670d1bcb4b4b2b0d4c51046199434bc5443410326e50a43529694c7aa328cd162e460b926604a1c312a8c4c43135cc8c6342a825c409a1e460792670519c3115c254409a2e29c60ca2b4587b2718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3216.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨142,
      wordBlock 18 60 0xc59db1046d144d16464599b2685c9ab49910264609dac29bc4ada532a211d1048981227049d2542705210314a8c5b5b268dd0c034488d12a3454b26aa0ac353144d1860528af1510c6aa32085ca5874aa8258b89b1029694c433328cd162e49d854833521c1494bc4c431318250b8ab18310ad26354a5652c60c8564961e29875161e49d672759 ++
      wordBlock 18 2 0xc59991364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3216.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨143,
      wordBlock 18 60 0xc923724adc4118cb92c82372561240789d94280d4ab6131a20c71231e48cdaa46441203548981227049d252b59509c14840536ab102ec6d7320f1c8c032670cad672b61d0c0b46f2d1c4894d6461992cf1c8217228826e50a41d290d4a5a529e95162e460b928704b5654870c4aa31310c5aa32761499c3468826eb0a61d45d712860c5c632718 ++
      wordBlock 18 4 0x2aa0710662aa271076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3216.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨144,
      wordBlock 18 52 0x2aa25479251ea8ada532a212260489c14840c52a32035d00cf40f2d056f44a826aa0a9a53144ccc33461994a2bc54431aa8c82172961d040f4aa8258b8a518310cd28704b07548705252d4d4bc4aa31310c4c6316a825c409b182ac6126704a0754670c5c40951025878ca2b4a1812c35c5c632718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3216.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨145,
      wordBlock 18 60 0x2aa24cd92c92271046c4b5b2681c9aa494a826e909d94276b0a500300ccca88336a9167445e512749500ad46f2c4d9314a8c64432689c9d272b18cad67411bd122344a8d1b2b4712d2a20c51331c691860471d12cf150d2d4a2bc54432961d040f471a26c409b94310ccca3349d852870520cd494bc9d84979426c60c42b4b584ca2b45d712860 ++
      wordBlock 18 3 0xa681c5990a689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3216.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3216 : BetaIrreducible8Modes.m3216.Ranked models[3]! BetaPrefixes.p331 30 60 :=
  (((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows1
