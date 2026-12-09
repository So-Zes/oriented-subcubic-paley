module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows11

def input0 : Chunk := ⟨48,
      wordBlock 18 60 0x86b4a2c8da444a9460b044c17940656c199209bc4495b84a021cd288076203588a16403391bca4ac9a71829c64a744ea6f1b046ec270b1bcacd1306eb027590a58c4baa88a22228d8aaa6428d92aa6c103b144013ac0557025a51252e12a8888762c1d932229518a7462a460a9462ad18b032ac470056b21ca80a6962c35930ce9510ab1c2cc70 ++
      wordBlock 18 7 0x4b4985b4a991206ea8275c066a8235c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m2568.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨49,
      wordBlock 18 54 0x89a2013aa066a8255c123c416d60ad644b4b85b5a2a8891a2298d6a64629c60b3442161e88a369513a71d2a718aa182c51304d7013ac0557024f10956425a510ea848f21252c49aa848ba12d6888762af18b0764a33a5462ad18056b018d608e942959872a2223592a224ca886aa22c3590a224a2ba5442cc70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m2568.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨50,
      wordBlock 18 60 0x89236ccd106ea8275ca618027a5123c69066b332416d60656c25ad0b58445ad1256c4b4b136aa102e852a216d68734a201d880d62a888b2a69500a5b5aa4c9aa462ac64b03c6c0f6b1402c6f2b34481bac09d66161e898764cf1a411aa860ab1d2c5130956425a51252e2af1a9182a470b11c0454b92a22a0f10535a1aa8928ae4cf2a535accf2 ++
      wordBlock 18 3 0x2d5ca99902b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m2568.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨51,
      wordBlock 18 60 0x86b4a2c8d933269112b044ecd0304bd816d605e50195b09bc42b610b694495b85b5a1cad8734a201d8ab26403391a2246ca91bca4ac99334a9918a71929d12a744ea260a99c2a6f1aa462ac64b046ec270b19c2cd1306eb027598587a22888aaa64aa9a5c62a718aa182c102b33c412d6848ba42a8b032accca0635a4aca0a6962c3590a224c33 ++
      wordBlock 18 13 0x2a7000ad702ba412d262688aa402c91306ea8275ca619813aa066aa16a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m2568.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨52,
      wordBlock 18 60 0x8d3019aa08d722c8da419aa064b044ec870b346c195b066482b5912d2e102e852a21cd2880762a888b2b64033a446e9910a64629d12a744ea918b046ecd1306eb2a860b040ec51304eb024f10956428f1123c8494b126aa121e848ba12d686b5a2af18b076422b928ce90d6a5462a460a9460454b908ce4c2bb03c829a510d2e1a2e92aa2ccf2 ++
      wordBlock 18 1 0x2b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m2568.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨53,
      wordBlock 18 58 0xa99929712a99d2c6c906ea8234c09d701ad6095722c8da419aa064a819ac1130ad6446f212d2e102e900ce428091bca4ac9a7182a074a83daa6f1b046ec6ca09d66228890a364cf1a411ac103b144012d604d7013ac09696121e84aa212d6888762c1da435a9518a9182a518056b21ca8888d64ca810d2e1a2e90a224a2ba5442cc70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m2568.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨54,
      wordBlock 18 57 0x19aa08d70255c8b2369066a5198195b06648495b840ba16d6900ae4033908d690f6a5b5aa500b03c6c11bb09c2c4c9b344c27590a58e228d898762c3390a369046b040ec51004eb0155c093c425591252c49aa84aa2221d8b0764c889332a90d6a54629d18a9182a51808e961ca8888d69d10ab182c0f20535829a5930cecc70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m2568.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨55,
      wordBlock 18 60 0x113c6241da419aa064a819aa318a9982c113b13c6c87005b581b5c08bd825ad09bc445ad11bc84b4b840ba142e880762035900ce428091a224a1ba5c429918a81d2a270b03dac11bb1326c4ceb1b28159506eb027598587a2288898769718a9c62a86004b58135c04eb025a510ea848f2848ba12d6928cc18d6908cea0f110d2e1a2e90a2294d6 ++
      wordBlock 18 6 0xad72268db2440234c066a827a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m2568.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨98,
      wordBlock 18 60 0x6a6b5aa76a419a92d6a519a9d1bb044ec4f1b13db208dc8d7326add044f4313d0d6f46add252d91aa66649999566999a0766a215aa666ae91ada5701d9c0a97264a911aa446e9446a5b5a9d12a744ea074a846ec0f1b1326c4ceb344f215cc8d8f2364c9a3740add1d274b4b64119a081a41134102a93c7135c66eb1a9a5a535accf2c9d67434b ++
      wordBlock 18 16 0x6b6b5c4a9716b696f6a89d2c6f6b246f24add256f4b5b6419993ac666a9a08d69695a88d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m2568.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨99,
      wordBlock 18 60 0xd044d94a8666499a66676b1a0766a999c076709c1c992a5b5a98d6a7182a0f6a8982c270b19c31364c856f215cc8a172364ca463415bd0c0f4712d2d2d98666a19a9046a71d2c103b0b2ac510c8a359b946a1c1c87072221c8a8a54629d18a9182a470a9462ad18c4aa31310c4d7316a8d052f42a8a7443468866eb1a860a5442cc70c9c634288 ++
      wordBlock 18 2 0xa419a9464⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m2568.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨101,
      wordBlock 18 60 0xa419a94f6b13db208dd05259d94681d9a1ad6ae91c0a9706b5c27072649ca89a744aa4c9aa462ac64b03c6c2f2b1326c670b1bcb1910c64631b5cc9a372918d02b7468d64119986666ea9a08572aa69046ab1d2c2cab33c72081c8a21a870721c1c888722a290d6a93c712a8c4c431318c5aa32761c5c43215966eb1a860a535accf2c9c634288 ++
      wordBlock 18 3 0x34b1a68235a5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m2568.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨105,
      wordBlock 18 59 0x1a48da499b4913652a19ca87122296d6a635aa260a9326c270b19c2c6cab1bcb1364c64432285ca4632b18cad672b61d0c0b4b4b6565198666a199aaa9a544e9c74b0b2ac513c8a372961d0a37471a6a1c1aa70721c1c888722a1ca70a54629d18a9182a470a9462ad18c4aa31310c4c6316a8d0aa346a866aa1a860a5442cc70c9c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m2568.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨106,
      wordBlock 18 60 0x681d9a1ad6aa21c488712a1cdaaa43da96d6a71929d12a9326a918ab192c0f1b140ec6f2b344b14a8c5c4b1910c6c6320adc9a372918ca5672b18cad6744a8d1a374712d1d274b4b64119986068205a085a411aac74b1442ccf1c5c6b2081c9d73296166e51a1a56a1c1aa70721c1c888729c29518a9183215966aa19bac6a181caa8a535accf2 ++
      wordBlock 18 9 0x2ccd164199a08d696969066b332718a8652a19a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m2568.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨108,
      wordBlock 18 60 0xc8d73435b646a994a8666499a66686b5ada5712a2911ba744a9d13a81d2a0f6aa462c11bb1326cd13c4d9314a8c64431918c82b7215cc8d932918cad672b61d02b744a866181a085a41129046a544ec510b144f2961d040d9194662a19b946a1c1c87072221ca70a9182a470a93c6a518d052d91ac6a982c0f266aa19bac72aa29510b33cb434b ++
      wordBlock 18 7 0x1adad68235a88da419a92d6b044f208d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m2568.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨112,
      wordBlock 18 60 0xd244c19aa113c6241dc8237235cd044f4313d1ab416d60656c199206d7022f608e9025ad09bc442f6113384549116b4495b840ba1cd2c446b215cc8d93268dd1d274b4b056541bac0a58c42ce898762c3390b3a4a2ec8214135c04eb0255909696122e84b5a1ad68b076422b928cf2761908cf115cc856414d60a694434b868ba2c35928ae4c33 ++
      wordBlock 18 4 0x76a84b5b91bc72b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m2568.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨113,
      wordBlock 18 57 0x34910d1442241dd044f431312d2e102e85b5a22808a86e4488c856f215cc8a172363c8d932688ca46344a8d1c42228d930d71510c8a2341030557025a51232848f2126aa121e84aa212d686b5a221d8b0764a33c4aa31310c5aa342a8d1aa015ac0635823a5872a22235908ce4ca8c5c434688056521a2e8b0d64288c5c632718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m2568.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨114,
      wordBlock 18 60 0x113c4455b123c718a8c9ab746add22a016d61133845ad8407a102e85b5a201d880d62a88908d71910c8d93268dca4632b18d02b74300d12a3468dd1d26161e868ae228888a36261d930d7151004d70139404eb0155c093c4256109694494b84aa2221d8abc62c1d928cf12a8c4c431318c8c6327610a564454b872a014d686aa22c3590a234288 ++
      wordBlock 18 2 0x903c74513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m2568.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨115,
      wordBlock 18 60 0x66a844f185aa21ad2c8237431006d7025ad11526102e850ba1cd2880762035898d6468892b264ca99334b1300c6d7320adc8c03268dca4634302d1c40159506eb22288898762aa9933c72085c8a2025a510ea848f2126aa121e848ba12d68abc64af2c4aa31310c5aa32318c9d8742a8d1aa018d6c5c4014d610b2a4288933cb1718c9c634288 ++
      wordBlock 18 6 0xb69240f1cad934910d2c681baa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m2568.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨116,
      wordBlock 18 59 0x1da289a2048f18b2364433c444b1b10d0c402da585b5a1cd28807622f68aa2240339286f115bc4c0314a8ca4632b18cad874710d1c4a161e868ae22888b0cf2085c8a234102d1c6812d6093c42559123c849aa8487a122e84b5b12a8c5aa32318d1aa018d610bc8454b92a224c2bc5c4029a510b2a1aa88b0d64288928ae4c33c9c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m2568.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨117,
      wordBlock 18 60 0x123c62a80c62a3235cc9d934113d0c4c1794076b023a40ad6442f6840ba14a88734a2a1e8aa2242f6932a714a8c5c4b1910c6463215bc85732363ca4632b18cad87415bd12a34712d1d241bac12eaa42ce933c71510c5c6b410304b5813ac093c4255909584494b8487a122e84b5a1ad6c9d84454b908ce4a8810d2e1a2e8b3c64a2b933cb175c ++
      wordBlock 18 10 0x76a82da4892232488c9d301baa08d33234c0556c44f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m2568.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨118,
      wordBlock 18 60 0xd244c1baa066aa1ad2890771112c82374113d0c40195b06648495b12b2a1cd2880762035900ce44a891b2a46f292b27111ac456f1364c52a31712c8c032b59cad874488d1c4b474906eb22288c5443171ac8a37275cd040f428d04d70139404eb025a584aa2221d8abc62c1dc4aa31310d0aa21ca8888d415940a6964288930cf175cc9d674288 ++
      wordBlock 18 4 0x11bc616d291bc72b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m2568.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨119,
      wordBlock 18 58 0x957048f1910cf1b10d0c4216d68aa231300c8c032364ca4632b61d0c0344a8d1c434712d2d2e1a2b930d71510c8a37471a0557024f10956425610969448f21252c49aa8487a122e84b5a2af18b0764a33c4aa31310c5aa32318d1aa018d608e9442f21152e1ca8888d642f292a224ca8c5c421aa88b0d64288928af1718c9c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m2568.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨120,
      wordBlock 18 60 0xc62a32518c9a172764d0237414905e50195b06d701dac096b42b590b58445ad11bc8495b12d2e101e840ba16d68686e1cd28807620f1898d62a8891b2a4ca99334b10adc52a31712c6443268dca4632b18d02b744a8d1a37474906eb2161e898764cf1c5443171ac8217275c093c425a50a3c4494b928cf21611152e4aca0535a1aa8933cb2759 ++
      wordBlock 18 15 0x1ba2076a82da4903c64cd1c92372b6406ea844d1d144c1d5c123c62a81910cf1764⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m2568.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨121,
      wordBlock 18 60 0x6ea819aa85aa21ad28887a2c8dc444b208dd0c401d940b694495b84a0216d68734a201d88a02403392b264cd2c456f1300c6d7320adc9a232918cad87471006eb029638587a22888aaa72288d040c12d610ea8494b8487a122e84b5a2c1d92bcb12a8c4c4316a8d0aa346a80635842f2930af46880a6962c3590a224c33c5c632718c9d674288 ++
      wordBlock 18 6 0x768a268891bc72b64d244f4b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m2568.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨122,
      wordBlock 18 60 0x8d7044f11156c48f18aa022c8dc62a3235cc94634113d0c4f435b04bd8195b06d7023a40ad642da510bd84b4b840ba14a88aa222cadc42b7111ac52a31910c85732918cac632b59d0c0f44a806eb042ce8b0cf1510c8217410204b5824f1123c8494b8487a122e84b5a1ad68b076422b0a564454b908ce4a88930ac29a510d2e1a2e928ae4c33 ++
      wordBlock 18 10 0x12bd81daa12d6e2488c64032900d244c19a2c8d301ad6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m2568.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨123,
      wordBlock 18 60 0xcad901baa06b5a241d8b2372764d044f431304bd826f10ad6446f212d2e102e852a24ac9c4c031712c85732300c8d93415bd0c034488d1c4b4749d2d2c1bac88a224cf1c5443171ac8a23275cd040c155c09696121e84aa212d686b5a221d8abc62c1dc4aa31310c4c6342a8056b21a1e872a2223505650434b868ba2c3590a224a2b933cb2759 ++
      wordBlock 18 3 0x1ba211bc646f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m2568.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨124,
      wordBlock 18 60 0xd044f4310d1ab416d60656c26f11256e102e85b5a201d880d64033908d64488912a3111ac456f1364c52a320adc8c032364c9a372749d02a740add122344a8d1d26161e88a36261d8b0cf1510c8217228dd0a34139404eb0155c09694494b84aa2221d8b07712a8c4c431318c9d87414bd0aa015ac872a22235930ac14d60a6964288930cf4288 ++
      wordBlock 18 11 0x1da2c959046f691bc749130668819aa113c71112c946326ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m2568.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨125,
      wordBlock 18 59 0x13a2d244019aa113c74113d0c4c25ad1152445ad12d2e102e84a02142e898d626f190a0246889286f215cc8d8f2364c9a372918d0c0f4710d2d2c159506eb2161e88a22261dc82172288d040c25610969448f28487a122e84b5a1ad6908ae4a33c4aa316a8c85872318d0aa346a80635842f2c856414d6868ba428890b2b1718c9c63434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m2568.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨140,
      wordBlock 18 59 0x99a2441989d92276a912664699b1912320cccb13448b91666c444b208dc9a174112d044caba42b694c033470b54233c42b7111ac6d73215cc8d93268dc9d2740a9d1a37474925654ca2e4587529634b0cf2081c82174103258b89b94290d4a5a529e94ca33458b9482b520cd494b5352c942e498d5281d258789a2e328ad261d530cf434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m2568.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨141,
      wordBlock 18 55 0x12b5c26440a6362ae90c03331c41102e47181284052d2d4c2dc4d9314a8c85732688ca4634b4b29878c510328b91866498792866530d7228dd040ca41d290d4a5a5328cd162e460b92660521c312a8c4c4342a825c409a1e4607926704b1814670c5c434688254409594258789a2e29c60ca2b458792c35531c3434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m2568.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2568 : BetaIrreducible8Modes.m2568.Ranked models[3]! BetaPrefixes.p331 26 56 :=
  (((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows11
