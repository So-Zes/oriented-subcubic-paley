module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows5

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x6c079b91a6ed65e074ac46ad02bb544eddaccc46b3159d40af50a9d80d76274d8a3766f26c199b0766e649b9aa6ea05ba8976911da6476a25db9476e91e1ad7a649ea447ae92b076ad326bcd2af40abd12b444ed4c9b53c6dc64bb192eccabb34aed02bb46b3689cdc0b3749cdd875364d5a27635cd8d936702d9c49e9a2ad347534c6eaa6dc74 ++
      wordBlock 18 46 0x7452ee1a5cc359db4b76d31db5b7a236b466bb236eda5bb6b732f6cdb5b36f6d4c4dd963b965732ce6e119bb6176205d91378075e8857ad72bdaab43c6d503b7652e444b92373266ccc0b56f1d85736285d9b29e19578695e9aaac33ab0d6ad3c7514bd458f535c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m1272.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0xcc07b3046cc46b502bd420750a9d80d76102d89d366f20cbd834c90e34839920e6a853a41532454f115524595b18d7063a4196b468ca1a64a3a818ea263ac98f34a5a1b968ce5a8996bc66c1d9b2366cad9b34b3689cdaa73712cdd273761d444f515bd4d935749d8d936702d9c4834d114d3065951a3c869a28eaa7634c968ae5aa99b0d7371a ++
      wordBlock 18 34 0x96e525da4cc19b322ecd8bb36d6cdbd859031644c654c8f68a5233976533266d857032d60d3c438ca1558465a58f32b514b0e46839590e5845594156b062f28e87a3b59970ce5dac988d662f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m1272.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x35650d5ac39874e6f24e07938664e5653961570ad5c33576b33046cc40b311ad42a76035d89d3628dd9bc8b6362de48b7a23686cda3336c0cdb1336e50dba439074e42d396b4eba44d8d936464d999374955d25581b571116c1d5b1916d4c5b5733712d444f511bd4d93608dd82b7635cd9c48ebac55d65582bd4d30e71a571d360855b0d56c74 ++
      wordBlock 18 42 0xd43c4b4c92d584d4f136a24daf15a6496cca5b6556dadcc5875264d4c4d68f25a68b32ce2d0b8b4812ed84d5033ad313da24f6a95d9459b29681dcc91b3266d4c0f615cd891366ca39695594bd458cba1e2e8b8baa92ec68bbaa352a4d4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m1272.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 50 0x320cd122e89074ab1b4656d295b536aa16d686d721cad883c622f6903ca4b4b2535895952a69529a550d2e14d690d2ca43529694a7a5328cd162e49d852835520ad48335252d4d4b8487a122e84b5a2c1d928cc942e268794c2b8687a4233930ac961e26eb0a61d4987527594b0d64cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3054.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 57 0x22460911c0981e276b0c488316b51910488d526364a4614033518da4b4b930b4a61e49c61286650d2d4c3590a364c7025460962e29074a43529460a5a531ea8ca33458b91d5c848ba12a884b5a1ad6888762c1d908ae42a893221181e499c12c60519c21a1e872a2223590bca4ca8256509718268b8ca2b4b0d54c7090a224a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3054.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 59 0x123182a078c48d32a25223632aa5122e4a0da241d890d4981e280d4aba432b29102e46441281e4ad652b614b5914635536aa142e889824ac9936a894d64a1992c74533ca14d686eb24aa929074a43529695162e4a1c12d59521c2121e84aa242a8250b89794460792635519c242f292b28961e26eb0a61d29c60cbaa45d7127598b3c642ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3054.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 52 0x260789a1b276b0c488488d526364b695463652d2e442b91b2a4b4b932b49aa832aa12718530d61a2b931c0a41d29694c433328cd162e460b948335252e122e84b5a221d8abc62c1d256b0971026c61181e499c12959888d642f2932a0951025650961e29c6128604b0d54c7086aa22c3590a224a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3054.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 58 0x32220c8a88b1922c74460ae141e890764433933249a1b2ae90ca88464414636850ba1cd288076442b912a095134b1d214d6868ac941e254609b1029074a43529694a7a5310cd162e520ad4833521c1494b92bca4cca250b89b18298d4ab18498d529594b5864a8825440961e26eb0ca2b45879261d4a181296186aa22cf1928ae4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3054.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 58 0x44879122e460b494a8306a8c488336a91910470ad201d508cd4b4b86d721cad88bda2a1e903ca442b912a24b4b2544ca9a550d2e42ce26c40a518310ccca334a0d52870520ad48705352e121e848ba12d686b5a2c1d933289a1e26c60ab188687a4233930ac9510268b89bac328ad28604a5852c35530ce1a2e8b0d64a2b930ce4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3054.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0xb12a6c4adb19d9a96369695c82b720cdc94b729da9113a8192a066a919aa476ab46d1b5c508cd4676536a99992666559a1e66d71a01d6a991c033701d9cb4ba446a911ba46b296d6a744a9d13a8076a074a81daa11bab696c076b13391a2e4a695434b528ad9a2eab0d5482b5352d919466e51a1a5a93c52635706a9161e498752c35530cda9a5 ++
      wordBlock 18 11 0x1a55969585c476b0235ab5b716b694adb02a6c0adb1226c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3054.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 18 58 0xb1236c4ad69181c3aa711c1ca76a81994c2d66649a07668e95aa66700cdc076a446ea076a846ea670aa462ada5b00aec270b19c11a2e4987927184a199434b528ad95946a199c288728ae9594a5c62a718b0b29162e460b928704b075487064651c870726aa90d6a54629d18a9182a470b11c12670519c191ac4b0d54c7066eb1a860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3054.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨16,
      wordBlock 18 60 0xb19d91a2b529c1c4707252dca33a546ea06645b5991ad676519dac68075a3a56ad65ada5701d9c1ad72d2e902ea56b296d6a81daa270aa462ada5b01dac0f6b13394a2b530d595946a585c288728ae9513475712870520ad4833521c1a8706a9c1c87072221c8a8a5462a460a91c2a4f1ab462c470498d529594b1829d104587928604b0d5a860 ++
      wordBlock 18 7 0x296adb1a26c68d7152e90adb02a6c0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3054.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 18 60 0xa819aa466a91daccc94407919104a4612b614b1912d64536a9901e666499b5c67651a01d681d9a1596ad65c076702a5c0ad706b69710a744a9daca81daa270aa462c076b03dac4c9b19c2c6cab1bcacdaa4b1d12cf1533c9a86670a22a718ab1d1162e4998127614a1c12d596a1c1c87072221c8a8a4359181e519c1261d4a1819bac6a181cbaa ++
      wordBlock 18 10 0x52b254aca716b690ada52b6c489b1236c4a9b12b5a5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3054.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨18,
      wordBlock 18 56 0x7152ec0ad529c1a470711c29113470ad2a6051b29999266655a01d6ad65ada5700cdc27072d2dcdaaa446e9d12a744ea11ba99c2a918b06aac4a8b19c127184a199a866728ae9513a5c62a718ab0d6c2ca458b9182e520cd494b662a1c888729c2a460a93c6a518460792670530adaa60458792c35530cd9aa86a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3054.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨19,
      wordBlock 18 60 0x499d126f14a9812c64500ad46ca52d2d4daa668799b5c67651a0766a999ab18700adc07671221c4a872d2dcdaaa446e9d12a76b2a074a81daa11bb01dac4a8b1bcacdaa468b92cf1528ad4cf26a5869513ab1d11d5c49d8528704b565482b520cd48705252d919466e51a870721c1c888a9182a470a93c6a518b33292959646b19bac6a181cbaa ++
      wordBlock 18 11 0x2c68953325c54ba5c694cca68199c470a546ea064a8199101e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3054.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨20,
      wordBlock 18 60 0xa5c69266453329a4607052dc470722b5c94ba444a9113a746d1c2b488d5267449bc546ca51bc94749652a195ac66649a26068e95aa646ad65c0ad709c1c488a446a911ba744ea01da846ec02bb06aac270b12a2cca84a695c28872aa527614b0752d59520ad48335252d9b94726aa9518a9182a470b3329281d530adc1aa4b1c1a9a572eaaac70 ++
      wordBlock 18 10 0xb1a252a6451b254acaa42b6a674b02b6c48db12b5171a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3054.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨21,
      wordBlock 18 60 0x7152ea676b12b51a2b529c1a87670eaa951b51b294c2d660799992676b1a3a56ad65ada572d2e95aca5b5a9910a99c2a918b12a2c6704987927184a1994a2b65651a86670a21ca2ba544e9718a9c62ac35b0b29162e460b926604b07548335252da8706a9c1c87072221c9aa729c29d18a9182a4f14607929594b1812860531c1a860a5442cc70 ++
      wordBlock 18 1 0x2a666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3054.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨22,
      wordBlock 18 60 0xb02a51a2ba5c694a7069695ca33a546ea1a5a919aa476440792c6451b2991ad66d719d9468075a0766ac61ab59701d9c1ad712a1cb4b736aa96d6a744a9daca8076a035a81dac0764b1d12cf1528ad4cf26a5869513ab1d128704b565482b520cd494b6a1c1c8707222290d6a5462a460a91c129594b585aa6072a21161e4987529616a181cbaa ++
      wordBlock 18 6 0xa5ab6c689b1a354aca716b6a674⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3054.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨23,
      wordBlock 18 60 0xb02b5a8767252e9112a444e9d1aa99811c2b4b19146f266d71a01d680d5a81d6ad65c0ad72a26911aa446e9710a744a9d13a846ea260a89c2a670ab696c1aab09c2cc2b4987928664b1d1a86670a229718a9c62c2ca458b926604a0d52c1d520cd494b5352da1a56a1c1c87072221c9aa4607926704b5854c2b45879175c530cd9bac6a181cbaa ++
      wordBlock 18 6 0xa999ac08d52b29cb49a42b6a676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3054.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨24,
      wordBlock 18 60 0x7152ec0ad5332a9113a8192a066468791c2b4a981999266d71a01d6a999ab186ad65c0ad72d2e911ba46b29d12a744ea074a81daa11bab696c076b06aac4a8468b9434b528ae9513ab0d6cc33520ad48705252d919466e51a1a56a1c1c87072221c8a8726a9ca70a5462a460a91c2a518b3329281d530adca884a5852c35530cd9bac6a6969510 ++
      wordBlock 18 1 0x12a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3054.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨25,
      wordBlock 18 60 0x69181a5a57052dc470729da9113a8192a066440791d10499d126f1500ad423351b294daa64079902e656b19a1e66d719d94681d1a076689c1a3a56a999ab596b695c07672d2dcdaaa40ba911ba81d2a076a89c2ada5b01dacdaa468b9434b528ad4c3565651caa9a9182a470a9462ad184b1829d1049d652c354b1c19bac72eaa9510ab1c2acf1 ++
      wordBlock 18 9 0x2c68968079c48d716b6a01eb1236c4ada5c694cca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3054.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨26,
      wordBlock 18 60 0xb19d9a46069695c470720adc94ba444ea066a919aa47645b591c2b49bc54635519d995ac66649999568075a27068e95a81d700cdc27071222911aa446e95aca5b5a9d13a76b2a076a846ea270a9bc6c076b06aacca8b36a929a565651c28847571482b520cd494b5352da1a5a5462a460a91c2a5184a0752c60530ad161e498752c35531c1a9a5 ++
      wordBlock 18 8 0xb1a35a5596656da95b716b690adb02a6c0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3054.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨27,
      wordBlock 18 60 0x440791a1e4a46146ca52d2d901e645719992668799b5c68075a07668565a2706a991aa666ae91c076706b5cb4ba40ba911ba46b29710a635a9910a8076a074a81daa11ba8982a918b01dac0f6b1325286650d2d4a2b6a199c288728ae9718a9c62c2ca458b9182e49981287068695a870721c1c888726a92635519c191ac45879261d66eb1a860 ++
      wordBlock 18 11 0x1c4764a9912a666ad6ec4a9b12b5a876a444ea064a819aa466⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3054.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨42,
      wordBlock 18 60 0x8435a135ca8192a435a9694195b09bc444c9116b44b4b872b620f188bda4ace92d2e4cada407a902ea446a911ba46b29d12a744ea01da81d2a076a846eada5b01dacc2b056541bac09d6442ce89876434bab0d4139404eb024f10956425611232848f21252e121e848ba12d6908ae4a339332ac0ca908cc14d60a6964a2b930ce4cf2a535accf2 ++
      wordBlock 18 9 0x2a31bb20aec8330a46e115c8ad92a266aa076c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3054.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨43,
      wordBlock 18 60 0x8ad9025180a3da135c90ab64af60a46044a8116b446f212d2e1b5c88bda448891a2246f292d2e902ea446e98d6a81d2a076a83daa11bab696c02bb01dac670b1b2ac6f2b32a0151006eb0286090a364c70a5652a860ab0d4135c04e5025a51232849aa84aa212d686b5a221d8b07642a8a7462a460056b023a58687a1ca890bc842ca90a22cc70 ++
      wordBlock 18 4 0xac6c2af612b3a2b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3054.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨44,
      wordBlock 18 60 0x86d6e2364902b42af11232610d6b21c01910064602918109c044c9116b44b4b85b5a20f18ad864b4ba40ba9daca8076a076a9bc6a918ab696c076b10aec4a8b133827590a182161e868ae261d90a369513aa182ac3504d70139404eb024f109584494b84aa2221d932229518a9182c470056b21ca892a229d10ab18014d6056521aa890a22cc70 ++
      wordBlock 18 3 0x2981bb20ac1913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3054.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨45,
      wordBlock 18 60 0x8435a16a886b4aa1a5b332415ad066481dac089c02918113244aca8407a1b5c8807622f68ad664ca9936aa902ea5c4298d6a64429cd2a744aa01da81daa260aa462c076b1324159505d701bac0a18042888587a1bac898764aa9a9c62a860ab1d024f10958443aa126aa121e848ba12d692bca4ccab332842f2a83c414d690a2242caa535aacf1 ++
      wordBlock 18 3 0x210ad8ad902af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3054.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨46,
      wordBlock 18 60 0x544c24600abc6a318ab074195b089c042701132446f212d2e14a885b5a1cad88bda40f292d2e911ba635a9d12a744ea01da80d6a11ba8982a918ab696c033b30aecdaa05442161e868ae9513a5c62a718aa182ac35b30cc12d60956425610a3c443aa12328494b126aa121e84aa212d68abc64a339332aa4601152c29a586aa2428890b2a4aa8 ++
      wordBlock 18 3 0x1b180ac621b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3054.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨47,
      wordBlock 18 60 0x8435a1d5ca819814a806460195b076b029181132446f212b2a14a886d721d9488bda402b908da42f6932a64daaa407a902ea46b29918a734aa074a81daa11bab192c076b10aec6ca054401bac0a18042ce12eaa434ba544ea860ab1d0139404eb024f1095642561848ba12d6928ce9518b3328454b8687a423392a221aa88b3c64aa8933caacf1 ++
      wordBlock 18 7 0x2115cb32a415130546025180abc448c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3054.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨48,
      wordBlock 18 60 0x842b623648ad92a01b08c6025180abc6135cb2328195b08d9044a88ad8640f291b2a911ba734aa01da80d6a11ba8982a6f1b00aec6cab30aecdaa054401bac09d64428812eaa1bac90a364baa04e5013ac0557025a5123c8494b126aa221d8b07642a8a5462a460056b21ca8888d64aca932a2ac600a6964288930ce4cf2a5442ac70ab3c6cc70 ++
      wordBlock 18 3 0x2215b0a46c4ac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3054.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1272 : BetaIrreducible8Modes.m1272.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span3054 : BetaIrreducible8Modes.m3054.Ranked models[3]! BetaPrefixes.p331 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows5
