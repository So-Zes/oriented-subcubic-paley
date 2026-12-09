module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible15Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible15Rows2

def input0 : Chunk := ⟨3,
      wordBlock 15 60 0x2b5468754ae2c2e846328766174cae206a4478a8315ac2c6a5c40c881a1e36346c78dd11da2403c891913026354e98a06540f28465698b0a607ac23585e510a6242c4a98da3287a5474c2999a048c49d0a4424a95235091a93a2488c953240f4885910d2344bc8a67258c4b58a5661306 ++
      wordBlock 15 21 0x2c50803a5c3881491ac3a2080a5039215a543ca9815ad2b62803303ca26646c88dab1bd237a9502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible15Modes.m1555.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 15 60 0x81e512ae344468c8da05408b899ba54e96a1116334281951b335888f15062b585e40bca991032346c68d8f1d953b5881d513022744ce899d5422a95956c6b1816b02d6381570a0e1794485891112a65644ace995332ac980a44291084c0d223171158c52a3098313a0488a9522441c8d0 ++
      wordBlock 15 29 0x152a4ee6a172158ccee50ab0a8e3652a652e64b1b254c9119223446b0c8f1d113b207681039207442b289d51b1aa6054c4ad22054c0ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible15Modes.m1555.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 15 60 0x89991a2237a95aa2e2668753a5ac2e943b2b366174cd6203c540cad616352e20640cc881a1e3744768900f203546c09d3140ca81e5432ad31614ad605ac700d6055c28585e50bd6214c4888d9d1b465444a8e985332ac98093a1246a4c0c9d1254c9033207a442c88691aaa56a1432548 ++
      wordBlock 15 25 0x240d4ea65e3140aab5c37189839308a772235246b0c8c9d10403280a50aca15a46c4a8795b0401981e503d224344ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible15Modes.m1555.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 15 60 0x2858540cad596342c6a5c40b8a990334346878dd11c2c3b2a768900f202b406a857911a22744c6898d533a274c503ca1194acaa6358c6b5816b1c01e815708d6141c488895318ca50d4a1e951132a66559301903848c891a9305274690ad221a4464a989538a82971136326e8d40d2843 ++
      wordBlock 15 24 0x4489305488d2074805900ca054c4838c6b1a20ad51793363a6e95339a74b5088b0b96332d668503287661711ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible15Modes.m1555.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 15 60 0xca99a2174436915d634e111d46bba5aa05719ae6b6281ce279d2d83a30a9648cc9d194334856952e119c42ba8e7b2af68a83a511aa48d49d2a81d6ceada3646ae31e0a9c2358a17254e505ce2ba40f48d6b4cd6c6d9ced66db1dd95cde56d676d636356ee8ee6ae15ece9cda3ad31ed15 ++
      wordBlock 15 36 0x6488e179c40d444aa57640ac89e2b5c6059206d33399375334476a66dc6cc25784d71b367326486ce89a21b446690cd239e54d263a6074c16b3a56f5b08d6346c8ae486⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible15Modes.m1555.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 15 60 0xc15184633a5b07260e8c2b1923326064e8ce81a42b488708ae119c42b99574c4ea21dd03d957b5941ca83a5246a4c149d2a2354ceaa0d5bcac21d8d0b8c1718ee686285c6c792173446710ce99a44348d6a8cd698d9ced32ed666ce8d9d5b44368c6f216982d645aceb6358479b396cac ++
      wordBlock 15 37 0x546bc91bb4bad335ae270b5417ae2ae28464c4c98d93ab4ac6b58f18ded05243a4c549d6979591ec959941b2a66906d2bdad3b5af30a87108e651d46bba5a995540ae6b5d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible15Modes.m1555.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 15 60 0xd6c4c1c1cca3a8da0e1532aa815c66b9ad8463140e3616352c6b19233286690ad2a5c2338857322e981d473da27b5941ca87a511aa48d498297a5446a9995b3ab68d6f2b2217182e68dd10c153856b1b16485c9539c433a66b4cda2d698ad645b1ab63db2a6a645cd56ce4da3ad666d62 ++
      wordBlock 15 36 0x6708c9c315ae918da5cce85b5ad2f1d2b8c2b9c21385a7743533705760b5c6e99c59942b3a2690cd239ec8bda9a4e54bd6c68d8d5b20d923b2a66906d23da56758f6b5a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible15Modes.m1555.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 15 60 0x7740f189ecabdaca0e541d288d5260a4e94c1aa235503aa0d5b3ab795711b2076442e305cd0c15382b308ce11ac5078a17181e363c90b9523344668cce21a20f488691ad519ac675acb68bda2cd9d1b3ab6886d18de41bcada62b5916b3ad8d5b1ed953b2af6886d11dac6c1d5d465c62 ++
      wordBlock 15 29 0x326264ead2ae93ad911b23d9233255e91ed2b2e211cca3ba5a995540b180e361ce96c6b192333a0690ad221a54b845708ce215ccaba88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible15Modes.m1555.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 15 60 0xca99a5675ad6b60d6c4c2a1cca3a8da231532b08c6281c6039c4f3a5b1a96358ca19a42b4886952e215c433a88751cf68a87950f4a5e95332a81d6ceba217447054e15ac50b8d8f242e488c9539a233a46903d221a56b58cb68bb59bb2bb688ed60dac773571436360cd1cde46d665b19 ++
      wordBlock 15 38 0x1d52e331a98d5b2ab6b5913c56b6b95ad55aca613ce669d51bba1a257540705ae2a0ce959dc99d13486691cd2adad63cab7b534bca97ad303adab5bd2b7ad710b1ab6446c8ce4ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible15Modes.m1555.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 15 60 0xb8cd82a30ac6281c6038d85854b24664e8d221a54b846732aea21dd13d95a0e9446688d5246a4e9510ea81d711b087646ae31dd10c153846708d6283c60b9223282e548ce219d23441e91ad699ad675b1b68b6f276c776b336746d10de56d8d6ca9d957b443688ba637747857b3a75b19 ++
      wordBlock 15 37 0x530270bd640b48136b36b55699ad8c6d2bdaa2c1cdcc9d05eaa52ce899d1b4466b56f2a6921d263ae2b611ac82d911b22b92af2a6654ed20ba4474ace95ed6c0c2a1dd2d502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible15Modes.m1555.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 15 60 0x3644910d223264c5ad7221a56f4c9123565614b071732320670b0e8a9da242bc984550cab4c582ab089636402b81eb1a3a36746d19419288e54ccc2224084814991132327644ed5201a406489891392b5a56c9123236646f11b53006881a20294294c65335491a1b234c9ca00e1032405 ++
      wordBlock 15 16 0x2364748d0b62a4e81b31a556b1cace995244ad02f2346816b131498297b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible15Modes.m1561.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨1,
      wordBlock 15 60 0x2a105620b07170e2e646440c8d1990341870b0ecaa01e40ea857911a227450b4a50d5a62b6358ab007a15042b485c1121624446f29419288e671120327604ed5201a4064ad695b24034895236a74890b5a206549899c93a72c2c951932b091a1306274091164684c954891200e44848da ++
      wordBlock 15 9 0x179554185ed0bdaa8065ad72b68815911e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible15Modes.m1561.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨3,
      wordBlock 15 60 0x32206e30dcc9da23b58807901aa2604c229d45428285a5432ad315acac15803d00d607ac2e08953132234746ce982a48149912406489c95b2448c89591b1236646f1d22440d037a202c691285256a4bc8a67252b4b58a14342f495984c18bd924295ad92b6490313202768901522448da ++
      wordBlock 15 7 0x12a396b4c81e223c5420b07170e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible15Modes.m1561.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨7,
      wordBlock 15 60 0x95b52b7888f15082a525614ac4170e2e64640cc88191a33207654ed62075448c89d11b0275150a0a1694a1ab5958aab1b2055c2a085690b1a254c4c88de52a66551932648989135227256b9123224c8da9d2242d6a93206f1711363299c96314a8c99584c18d91a445276895a644848da ++
      wordBlock 15 23 0x5e216a84ae099c133a88da216981b45c593a42c655ac12a2e5644cd02256817a05a97b42f6ab5a56b5c885⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible15Modes.m1561.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨8,
      wordBlock 15 60 0x95bc40d4a8415292c1c5844c81991037186e64ed11dac403c8d8130726114ea29dc94a1a9505432b05601ac0ab81eb0a8216344858d1d1b3a3794aa3982b338a676120526464ec92b5c89591bc85ad10340de880b1a44ad49b1952b4b58a50ccacc2f64b5b24419320276890152b4c890 ++
      wordBlock 15 6 0xb9893032f689531402a806⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible15Modes.m1561.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨10,
      wordBlock 15 60 0x2c1c6468d061c2c3b2a768901aa15e448c8d813a8a95056c6b0556112c6c803d02ae1504488895318ca5064a2395332a8c90193b5489891392b5a56c900b201a44891b5300674890b5aa4c880b1a44b1917113632a069421ac2c846930b0a029b234c9ca00e40d4883240c4c812b4c890 ++
      wordBlock 15 11 0x4475527469058c6817a3071303260a99326481508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible15Modes.m1561.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨14,
      wordBlock 15 60 0x6f2ae246a26544eb59d6c6b0b66322cd2bb2a76b1b05e613cc9d194334856952e669d4cbd957b4541ae895d246a4e953a6b675843b23571b304f60b5c26b8dd3282e732d207a46b5a66b636c98ded6d916c91da47b495e4ad64eba2b8579b473a4ca1bd698ee91616bcd22decad6ced6c ++
      wordBlock 15 25 0x5913c91b9c299dab6b1b1bd69732b5ed2a708ce219cc9b99577455336a675503b9a38a17182e3666b0b4b1b4a1b674⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible15Modes.m1561.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨15,
      wordBlock 15 60 0xda21b58d82f30b564c0ce81a42b48870b4ee31ecad06ba4c14c1ab6756f2b0876342c8d5ce2c16b8ad31ba6485ce65a46b5b1b6486c98ded1bdada48b4976b6ad6f5b20b645b2536b5bc95b1b5a241c21b9907519447aa22d4c8c60d9d398dab67274995122d31e16bd958d93b6916d6c ++
      wordBlock 15 30 0x297963326d6b6379c42ba88a99d541ae32e11ac5098a171b1e366ce2d9d31ac2d2c66368de55c4ad0daa89b513ad315aceb63574831936695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible15Modes.m1561.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨17,
      wordBlock 15 60 0xcd2ac17985ab246690ad6a5c2d399a7532ee31dccd05ea48d498297a5306a9d35422c685910b23573b304f60b5c9539ccb3b96910d699ad65b24364a6d2ada59bd8da48b49d6b6ad6e5b20b645b2476906d69dad4ced2c6d50f5b8c57357143668e6ce4de46a245d22cd22d93b64aed22 ++
      wordBlock 15 26 0x1bca54686d62de32d70b8427322ee86a665506ba218a171b16716ce994b818da3891712b6982d8f5d20c2d385b31916326⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible15Modes.m1561.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨21,
      wordBlock 15 60 0xa0bd491a9305274aa535bcac685903b22171b2e7160b5c2578ad324464a9ca919c3b3996751d207a44348d6b59d6c6d921b25364c6d20da55bda37b5b49d6b6ad6f5b20b6436c8b6486c91da47b5a76b5b3b46890f256990564eb1b595a7591b0ab7107447aa22e3066ce56c66e916cac ++
      wordBlock 15 28 0x732aea2ea675c65c6c79c59ac2d2c6d286e245c4ad44cc6458c8d85ab24664c0c9d19d034856910d2a5c2d3a997718f189ecabdac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible15Modes.m1561.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨22,
      wordBlock 15 60 0x6d10e24dc4ad0daa1bb748f191ed10650cd215a4434a96b52ea65d51bb8c7732f689ed6512ba9d35b3ab795711b22173b304f60b5c2578a83242e4a9cee5a40f488695ad6b2da41b4ab7b4b5bd6c83648ed20dad3b5ad9da6890d646e20e87ae68ece22de46d665b19c641b589bd96c95 ++
      wordBlock 15 40 0x63556b29ad63982753d43ba894d4ecaa516346c8c5d29c68992399d9378cdaa8c2b9c433a8b774543d2a6654ceaa03540ee6a6159c50b8c0f1b16363ce219d2b3a632a0a58d94234a1b1b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible15Modes.m1561.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 15 60 0xc647b2a7688ed63648cc9d1a44399a7532ea8decad05ea0d744ae89ad246a4e954a6c21d910b8d984d71a36488c9539ccb3a8e903d6b3ad8db2636906f6b692ed275b20b645b243648ed20da4bb5a76b5e569d646e10dc41bba3ba2b857b1b06711ce9cc6d5d265a63b6337489b48b7b2 ++
      wordBlock 15 28 0x6902ee6aa366332c6e169736aa30a9708ce64dccaba8ba2358a0f182e3636b0ba5418d936746d10e245c49ba4ea899513ae90616c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible15Modes.m1561.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨0,
      wordBlock 15 55 0x6644ed29da942ba8d895a5ab5a81e7133236b46f42f526c70dc89ba14ce29d894232d5a95072b3a57a4c859957333266a130326084c1498f13a6488691d52a6c885910d22ae469911e3206765503aa24644e8ad8e055c4a98d9c56a4bc8a95a95984c19222c883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible15Modes.m1571.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨1,
      wordBlock 15 57 0x207242ba898d13940ce81e703d226746888de85418ad417152f2c6c70d8f1ba037449d31423287252b0b18d6b0428585592a225674af499544c10982931e27204e89221a4464a99220a443488891a64478cc81d153b44891913a236054c6ad32242c4888d9c99ca65613a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible15Modes.m1571.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨3,
      wordBlock 15 53 0x11ae81e51238bd49ba04ec4a1c94acac6058cab56a142c2f295112a3a57a4caa99a333509c813a2274c4eb1220a46048ea9532443488891a323c8c8d19903b2a7688ed62075448c898113a2b4c56b31216244468e8da31bc8ad497913632a56a17a4acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible15Modes.m1571.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨7,
      wordBlock 15 46 0xad62d4c5ab4b58e142ca1a95072bd2655ccd1246448d498293a3274c4eb1215a4354a9a953a468c8f22356640cc8d1d953b5880d50af2b59815703d636746d12a0a56a4bc89ba34c649d394ad2d629599335640d4883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible15Modes.m1571.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨8,
      wordBlock 15 49 0x21632e205c54bcb27485064a5796152d605ac7287a5644acb95e93216666123024644c1098293a3274c90a12a6254e910b221a46448d3203c46acc0d19103b5885791b02b4c890b1b3a37915052c646e8d31942f4959932b12a4481a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible15Modes.m1571.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨9,
      wordBlock 15 52 0x56c112b227a96312e205ea4dc89ba14c629d213a6295e5852b0ad6b02d6585072b225674ad199a248c09821305274c90ad2a6254d4ab2958240c48d191a7235481599103b2a85791b02b4c56b302ae07ac48589531b44a829791343332b1214c883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible15Modes.m1571.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨10,
      wordBlock 15 51 0xa0c08d4a02e40648d895b0c0ce2a325e58bd49ba14e98a5796ad2d6585590bd650d4ac8995333409191304274c90a12a6a54e4ab3206244148869191234646a901e323476550af2b4c56b303d6254c6d18de456a4b1917914e9cb58a546481a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible15Modes.m1571.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨11,
      wordBlock 15 48 0x446a8d8d5a594194ec4a0ad6ad2d635acb0a1617acace99a13344918123226064c149d124284857232246ac8f2203c46acc81991a3b2a768900f202b406aa86607ac4858d9d1b4637914292c646e8d4ad2d62850d2865214c8d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible15Modes.m1571.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

theorem span1555 : AlphaIrreducible15Modes.m1555.Ranked models[1]! AlphaPrefixes.p31 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9)))))

theorem span1561 : AlphaIrreducible15Modes.m1561.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21)))))

theorem span1571 : AlphaIrreducible15Modes.m1571.Ranked models[1]! AlphaPrefixes.p32 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))


end Seven.GateBits.AlphaIrreducible15Rows2
