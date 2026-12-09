module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible16Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible16Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x225644d4cc1a05e40d7027a05ac4c5243c56d4b91243558992a4481591ab2c1c5844b99191a341870b0e8aa01e42bc891913a261154c6ad3160aac2258d900ae01ac4a98da3283254ccc15236a74890b5aa4c81bd1a44a14a74e24685ec8d91a4294c9cb5b240d4ad9992a4819202c803 ++
      wordBlock 15 39 0x74a952e46b1232a5434ac6991333266e0ce8d1daa40c689991af274650a6a54d521aa7456b8b55206742a685cd1236266c4f58d0d1aa6378caa1998b3394891a04e812a6c0d3234c85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible16Modes.m1585.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 15 60 0x85bd222246448f294064078815911e2a105620b07170e2e646440c8d1a0c34466e30e161d95403c81d50af22744c1ca141531ab4c56c6b15600f402b85410ad2242c4888d9d1bca5064a2399c446d50b5a20681bc99c93a74234951848d098313a0488aa00d6b648d0992a4c8122448da ++
      wordBlock 15 21 0x44e83738853a652a4682b505c18b8b4a1c9468a88c9d615202b6a5c88d019bb448c091d53034290⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible16Modes.m1585.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 15 60 0x4ab298194242c0585bd23ca548901e206a4478a84160e2c225c38b99191037186e64ed11dac406a891930726114ea2a14142d2a19582b007a1704429890b132234746ce8de52a6660accec440d1a44a149791343299c94ad2d6295984c18a0297b25ad9234264a9320276891212b4c8da ++
      wordBlock 15 20 0x281b2a86570cca5409d02564611ba14c629d8942128723334817a04f40b526205c88dda2419⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible16Modes.m1585.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 15 60 0x4ac09da54b5ac4c85bd22ae4794a9199b44478a8415882e1c5cc8c81991033206e30eca9dac40ea8919130227446c09d45428294356b2b156055c2a0858d1216254c6f2954733888da9d2242d6a93206f46912e226c653392c62951932b09831b23488a993a441cc95276891212b4c8da ++
      wordBlock 15 35 0x46550b1ab4b819d1b5a652912326608139234409591305680b831b114c8c99894a42958588b0b421784a83990b3230895a05e816a4c789c813ac2e446ed123aa559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible16Modes.m1585.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 15 60 0x2620548120ca5604c0cb016455c8f2203c40d4a84160e32066e30dcc9da2406a9839308a7515286a54150cab5956c6b05600f4035815703d6214c4858d1d1b3a368caa399d885ae06f46912f22b58a1434acc99aa5014bd91b23485295216b6488395b2481899013b4480a95a644848da ++
      wordBlock 15 12 0x22265e296aa11232a025464dc8ad4c5ab444acccd2374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible16Modes.m1585.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 15 60 0x91572a448d595852c1c6468e161d153b2a768901aa15e4468891913a23604ea2a98d5acac15584500d6055c2a0891112a63194a2395332a8e60a91b5300674890b5aa4c880b1a44a829711363298c93a7281a508708d0bd91b234a90a00d6b642069035220c9031320480a95a6401c890 ++
      wordBlock 15 18 0x88e91955aa91aa50271b112256817a307122c2b6a95813032c4c852120ae4194888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible16Modes.m1585.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 15 60 0xa9b369d2d68dc4cc12b848f1b66722d90bb46984f30b5648cc9d194334856952e669d4cd05ea0d744ae89ad246a4e953a6c21d903b23571b304f60b5c2578dd3242e4a9ca0b9ccb481e91ad6c6c6add31bba3a1eb7356e8ae15ece9cc6d5b473a4cba459a45b48b7b2b4996b676916d6c ++
      wordBlock 15 37 0x36a1b4a9b429cd554f1c6b8d235c35bb8ba4cd54d6e72e29ec91b9d5b489b656b617b295cc9b9aba99b53d71af63666b0b4b1b4a1b04e612ada19b54b7a27364ea468275123⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible16Modes.m1585.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 15 60 0xc6d99c8b642ec8cda35b531835b0b5648cce81a22b4856910e169dc63c627958f6b2835d246a60d59cab6756f2b1a16442c8d5c55b8d9738b15a6374c90b92233876732d6c6d121e4ad320ac9d636b44838437320e98dd465075b8c5857b18331b5a1bd51230b5b64eb499b2576916d6c ++
      wordBlock 15 55 0x154c339562a8696b64cb5a1e76e6720e261cc43c85a25d4c42a3454e0a9d154a2c795902c2e78cc33ab6902d6b8ca41adab656b4b994834b5b872711151d70a76284c5598c7b1af6706ce2cd615ac452e0ae1da50d84ab6466cc4e121dda5520b48769d2e265cda⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible16Modes.m1585.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨17,
      wordBlock 15 60 0xc12b9c8b3b4ec85da99b56982f309e648cc98194334856952e141c2d399a7532ee31dccbda27b59417a9235260a60d5316a74d508ace56442c8d5cecc13d82d71ba6485c9539ccb3a8e772d221a46b5a63448792b4c82c6d50f5b8c5847b143668e6f236b32e91364e6d236b6764aed6c ++
      wordBlock 15 45 0x34a5d688e1a2a72e35c696ad6069986908d2e544baa94629ec661a40b5b0d2deae456123652b0ae7084e1c9dc8bba1a8c153d7057631ece2d942182730956d0cdea5c2439b27522eed282754d9aa416b46d7a5cda⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible16Modes.m1585.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 15 60 0x6740d215a54b85a7546f189ecabdaca0bd491a93a5306ad9d5bcab88d8d0b2217156e7160b5c2578a83242e548ce1da40f4886b59d6c6ced1a243c95a641593ac6d6569d646c2adc41b990751941d6a22d4c8b8c5847b1836711636ad9ca86f5b19c2d7b2b1b273691b4996c8f64aed22 ++
      wordBlock 15 26 0x2a706350d290e1c9c55d475aa338ab318f3585a58da50db3136a97090ea46a905a74b6238a433916769d919b46982f3246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible16Modes.m1585.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 15 60 0xb607736b148636cda99b56984f30b5650cd215a4434a97334ea65d51bb8c7732f689ed6512ba5e953a6a8456ceade5640ec885cecc13d82d71506374c91192a7481e910d2b5ac675a63c95a641636b4486b23710743d7055e360cd1d9c45b473791a1bd6b330b5e691dac4decb64aed6c ++
      wordBlock 15 45 0x34a57b04d685cd5338469414bb1bd0db01c52d43ba899e173c53d8ac31986344cac1a52296f696bdaa8e2ae86754f5aa035466e666310ce959d8995052c6d286c255b4337a26f52e6c9d48bbb4a2475366a905af4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible16Modes.m1585.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨24,
      wordBlock 15 60 0xc6d99c8b3b4ed0560bcc91993a34886952e669d4cbd957b4541ae895d246a4e95422a94d843b2076442e366135c5418d1b1ba6488c9539ccb441e903d221ac675a66b59d6c74c832b4e8906356e10dd31d505ba2b857b1b06711ce9cc6d6d8cdd22c2d7b455b2736916f656932d91ed6c ++
      wordBlock 15 42 0x292b5318c6ace6a9a505908633ae1adc4c3b8ba62154d6e2a5d2ac5618d432acb5b56d62c68dc55ba8ba22b5466e82dd1ac6bcd6174a86a99609cdaa5cd93a91a09d5482d21da74b6077133091e290⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible16Modes.m1585.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 15 54 0x8d619953b2a856513a23634ea2a8795b1ac15584700ae054c0f28953133a31ac6d1941d288e67111b4236a7488e91a16c549d036a34a96352f2a6879615ad63943c4c0ca0317b5488c9939401a8055ad7221656f120626464ed1202a44e4ad3200e44ac8da⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible16Modes.m1587.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨1,
      wordBlock 15 60 0x2e106468ecaa23544e88d8d3072650543cb055628402b844712162444688941d288e60acca02368488cc031d2042d688155262a4e81bd101634815ac2e20a0794232c60846b0a1650f4ace246a4c0ca0297b236469531324264e500cb5b256f4c95240c4c889da13b54ad9201a44848da ++
      wordBlock 15 2 0xe0a9520⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible16Modes.m1587.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨3,
      wordBlock 15 57 0x1da24ca0a14142f2c6c5aa3007a01ac0a9854112a626746358d111b3a54ccae299c446d50b4a40e54990366348c8c62c6a5c40bca9b1a374498d533a274c503d33449d114052f686c89223264e500cb5b2103481e95b32b68903132026444ec9202a44e4ad3201a44848da⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible16Modes.m1587.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨7,
      wordBlock 15 58 0xb071732303c6468d841d9544e8a1415b1ac1558a0b1b2242c4a98de5288e54ccaa09940950e44cc8c6285656b0b88281e508ca5656304235850b0bca544123527445ec8d91a42b4a9899396b64206903d234664a920526404ed09daa403480a91212b5a56c9007224246d48de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible16Modes.m1587.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨8,
      wordBlock 15 60 0x361076b100f260e4c2aa1414a8aa6056b2ad8d636401e806b02a6215c4ce8c6b1b3a3794a2395412b8a6714ce9236a74890b4a40e5490a93206cc0de880b101a34ac8992856540cb1a979536346e8933a274c52b32a2266894062f685ed4d91a42b488cb5b2648a405489095ae44848d9 ++
      wordBlock 15 6 0xbd62a2391025838b0a978c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible16Modes.m1587.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨10,
      wordBlock 15 60 0x341c6e30ed1201e405680d503a224644e88d8d4282951543ca9815b1ac155847007a015c03581e5283a511ca999541305667111b4236a6014e91a16c4a86a93a06d40de902b2264a15950352b2b0ae50f4ace2606500cd902d6b910b234656c920626464ed1201a4484ad3224644ac8da ++
      wordBlock 15 2 0x25489995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible16Modes.m1587.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨14,
      wordBlock 15 60 0xda34c2658cd3246690ae615d2f506ca1d349d2981d4c6a9d3640ec8d5d2bc2658d0f242e4a9cd6ba21748d33b4792b593b591ed2b60e8c2a58d63885a0e9446aa236159c6078d8d8da31b56f2ae255d263a4ea1b5437aa275acec2d98c8f348b64e6d22ded6d265adeb647b2576916d6b ++
      wordBlock 15 11 0xd6d696f696b6b0b4b1b4a1b9b2a9b369d31b66769⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible16Modes.m1587.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨15,
      wordBlock 15 60 0x6910d6b1c2f399a74bcf181ecabdaca257491aa365508ad9d5c42c235c50b8d984af15ae332c6878dd3244654cce65a44348d6b4cd6c6ced5a24365079215922c6f656cd940c1d18d63846ba218c0f1b1e6886368e241d26544cb59d74831916323cd20d939b4837b2b5bd6c8f64aed6c ++
      wordBlock 15 10 0x2c6339b277698a571b5e72260d8ca159d13485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible16Modes.m1587.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨17,
      wordBlock 15 60 0x64c0d215a54b85e7334ea65dc6505ea48d4bcaa6354e9b221646ae365ce2b9d3826705ae332c9539ad73996774d635ad335acb3b2689cd941b5ab78c79234c82c6f6569d120c2a5c233ba2a99d82a70ace688636ad9d1bcad0d9a89d6c6ae916169c6418c8b348b64e6f696932d916c91 ++
      wordBlock 15 15 0xca81ac2b04e6d0ae121c273a91a9b369d2d795c4cda35b5336aced61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible16Modes.m1587.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨21,
      wordBlock 15 60 0x6b58e179ccd3a997b2b491a9305274a5e551b2a74d52bad9d5bcac2358d1b2076442c8d5c50b8d9921724464a9ca0795333996903d221a5675b1b3b46ca0f2429905648b1bd95af448eb20d940e119d303a88b8c17443142e71074915133190364e6d20decad245ad9b6416c8f6906d6c ++
      wordBlock 15 15 0x14ccb44ce9436ce1548ed885b18c52b9c8b6546d4c6744d215a4434a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible16Modes.m1587.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨22,
      wordBlock 15 60 0xdac2c179a2338997532ea81dcd3daca98d53a6a95d8d1b22171b2e7160b5c90b9223254e503ce659dd3481e910d2b2dad5bc63c91b1b36c232b5e890d122c2a5d303ba2a88d7347054e74c636ad9d1bcab89074914366a24544eb4c16c6ae916169cd2bb2a5b2736916f6b6932d91ec91 ++
      wordBlock 15 20 0xcae754cea3854f1cec2d95b4b5b8817111a50db2337a27091548ee6d6722ced9b46b6a66d59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible16Modes.m1587.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨24,
      wordBlock 15 60 0x6952e265cc2b99a74bcea65dc63d95a0bd41b28995246a4e94c0ea74d508b1a36442e715d2bc16b84af0996343c911a217481e910d235a5675a66b59d6c6ced1a2458d9cad7ac83695b0746358e655d303a88a1e5540f1b1b891a1b56b3ae915d23c2d98c8ed265ad9b641b2576916d6b ++
      wordBlock 15 26 0x34a5b25e64ccceb2c796333d94ac689c445460a58d61432a1e943612ae121cdad04ec6d7b217689ed1a616ac6699233274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible16Modes.m1587.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨0,
      wordBlock 15 60 0x488695312a7488691a32354ed120355698b53200f40f58da328d25689103220a487891619a2334670d0e1aa043408c8d311a7243554530216268c4d58c3320ae41914292c646864dd1a74e5034b0b211a4286943330b266a92342b2a5878b8d1a29345890a530ca61a52c6b0d640d4a2b ++
      wordBlock 15 1 0x13a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible16Modes.m1597.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨1,
      wordBlock 15 60 0x4858910d2a7488520564478ad0170632346640ecaa07542bc9989415a87256c7007a015c48589911bc8883131e27204eb0cd0204546989182042c4d08c3d20ae46448f24ce4a10d616423495184c189d015902b2a5c68b8f1a2b375891153af2c7258e90a3216748d094572ab261a4cf2 ++
      wordBlock 15 2 0x25794833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible16Modes.m1597.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨3,
      wordBlock 15 58 0x12a610353b4476b113026464ec4ad315acad4c81eb121626446ce8da24c4098f13ac334470d5023234c486a91812acc085810d1342268c4d58c33232247915a92f226865339295a5ac50a1a17a4a199599335498315102c325c68dd49bac485298794302c3558e50b22554ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible16Modes.m1597.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨7,
      wordBlock 15 60 0x42c70338c8d1990362276b103aa27446c099895acab63588b02ae242c4a989911b3a3794a83990b32308819106263c4eb0cd02046469091d52acc08589a122ae46448f22e2299c96314a8c260c4e80ac817192e345c78dd624454a90a1894b02c7258e90a32164488391a12aa6555ccf2 ++
      wordBlock 15 1 0x1195⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible16Modes.m1597.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨8,
      wordBlock 15 59 0x85696b0101e32066440ed1201e406a8d81314a7625698ad655b1ad4c5ab503d6242c6ce8de4440c90f1310275870d51a624354ab29581514c083810d134626ac619911122ae47915a92f22b58a14342f494332b3266a95102b225878b8c9ba9375890a53aca96052c4a58d61ac288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible16Modes.m1597.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨10,
      wordBlock 15 60 0x488c8d815a62d4c803d087a11644888c652a0c882921e24584c40cd119a33868810d023234c486a95652b02a2b5459020e30f4832911122aca8296322e226e8d3a7281a5086b0b261612342a205444aca961e2e3268b0dd5a5484c349d654b1ac32586b0a2240d4a2c95532aae6194c34 ++
      wordBlock 15 1 0x4232⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible16Modes.m1597.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span1585 : AlphaIrreducible16Modes.m1585.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11)))))

theorem span1587 : AlphaIrreducible16Modes.m1587.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23)))))

theorem span1597 : AlphaIrreducible16Modes.m1597.Ranked models[1]! AlphaPrefixes.p31 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input29 (by decide +kernel) h29))))


end Seven.GateBits.AlphaIrreducible16Rows0
