module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix31111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible15Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible15Rows1

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0xb142ac52ab152516d6464611d94476b12635499c1281d4a5652c604b5852da5519c146f2536a9901e66441991866d71a9186a981ab59700adc1aa72a21cb4ba407a902ea52a29d10a7652a01da80d6a0f1ab182ada5b03cac4884735946886446198d666571aa1d72b2a90a8ab586c0a8b152d195c518cd474b642a199946ae95c070a735aa070 ++
      wordBlock 18 44 0x72e36ace645c4d4ca94a06d91ad6616199926aa85ca89a43ba911ba744aac64b01dac12bb1326c52847441981ea56b2c42b46151185c471b91cad49ac54689532b590ee683d9aaa56ae75ca8d72b269c56a71ba9ceea84c2a15bab19aad64b01a2c130⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible15Modes.m1554.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0xa856ead64b01a2c130b05cec50ab14a818d606440191808980227008e9429180a56442701122044a88687a1ca8876521dac888d62260889c22b618b696427090bca4aca930ae901ea52a29d94a8076a035ab696c488b12a0142e0a0744233110ae1b1888d862ba5a4572a159b152c195c0665022f11132845aa870ba1cd68a8769cd6a81c2a118 ++
      wordBlock 18 40 0x116341858062604468a764aa0b5b32b62b9dab58c18d20656c19920a56e22b088bda4ac9a417a911ba846eac64b04cec4c90606c281b1162a1b1b8744a22a188ac623308aa762aa58ac6e4a8d92c2e4d2aa456e9c56a71ba9cee⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible15Modes.m1554.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0xa71baa15bab19aad64b142ac549c46b71713c5e4b22a1c8e9341add1c2f4733d1dcf478a646b19910664619b5c680d5a9186a981ab61700adca8872d2e901ea52a29d10a80d6a0f1ab182ada5b1222c4a8c407b1710c8983402bd09c3468866359aa1d72b2a90a8a70baad61b152ec5aac5e532070c8e97463366651aba5702a2a070a84631118 ++
      wordBlock 18 33 0x1cb8dab39b17536a86ecc2dd18d998506616199926aa85ca89a7152ac64b1326c508b14a322a0c8ac32364d1c2b47326a56695acb10af2235d0bc9985466349aa9d6aa95ca8d72b269c56⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible15Modes.m1554.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0xc867722a1c8e9341add1c2f4733052a018d60644019180898023a50a4602959109c042f21122044a81152e1a1e86d721dac888d622708ad662b618b696423390bca4aca930ae4ca8c407b102ec5b5b201dc9bc7402bd1a2346ca050b8181e088d4281d108ce2ba5c5e532070c8e9741aa06570199408bc423611132845aa8735b10a8c4463474b ++
      wordBlock 18 31 0x322740656c44c9115261c2d88bda2aa192b2722b0d05cf4732d1d262c60050b419540a06c42361162a1b1b873ba1d1288a8622b188b862a9d8aa964a8d92c2f11adc5c4f1792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible15Modes.m1554.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0xd1dcc942e252a095ac25b589710268789b18298d4a6f12ac60ab592ad84c42b31220c4a831bc8cb4b460791910464611dac498d526f14a0752c604b5852da551b294c2b536ab101ec40bb115cc5b5b201dc8567402bd09c34688299c0aa60313291994473594688532a311acc5e5323a52a874aba5316a8c63346571463351d2f10a8c44632361 ++
      wordBlock 18 30 0xc8b84ab1b498d9281b530b72330c8d93412bc88d742f225c4caa6431428c52a319d91898465511c564a2612c664b2954cadc46b71713c5e4b2098c84c322a1c8e9341ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible15Modes.m1554.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x8f09a3ce68f3ba52b194c025d1298c026a0d9ac6cb42e2d2a4bb613540cd6d135bc4d79439214e48d3ad7138464f5853da24f6a956d155bc559135765166ca5a40a32668ed863daa948ce5d949891262859ab2a6b4c9ad70ba6635110e44439329571356205599459a3633028cd84b502358ccd71339408ea1d4f0b93c66558cd58448ca065281 ++
      wordBlock 18 29 0xe50039614eb9c5650d695b8cb1a52f62d100ba642ee94d440359d8e44039608eb8d3ae753cad55d4d577356201594456551668959d2d685c5a20232c18cb863300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible15Modes.m1554.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0xad506bce6af3bad070b45cedcd6b7552e118b856ee5494e11939024f5853da24f6a9567455b4559035765166ca59d31681d5a469b02e6c2a5b1aa6e119b8816e409ba66740cdd07476205d9037644de01d7ad32b02ead11ab481ad2a6bdaab40ced0f1b7346dd94b8076e4444f2a5571359a35d0f176346bc2eaf5853c2e4f199ea8db932ae502 ++
      wordBlock 18 36 0x7a83556366c6b5b8806e991ea897ae72b500b41dad440b744ae11b4f0993cad5584d56b155dcd588056511595459d2d68806c2a1b0ee6ee95d070743d9d9847a309e9847a671eb8d7ae76b4c2ad3aab52a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible15Modes.m1554.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨17,
      wordBlock 18 60 0xb5506dcd6b7552e118b856ee4c20c91834a90e4085244149d054811644c624419234654c1a46a32668ed863ca98f68a5233949125cd197652624498a166aca9ad326b5cac0bab4a9af68ad033b41d2d0f1b5112dcd1b744edd94b8076e11ab921432810d0b8523316110681d8cd865303b8570336114bc464ca8f0ba52819a8766a8dad40abc66 ++
      wordBlock 18 36 0x94ac033a41650c658d1a66a32e68f2b66a1b0d11855038ce88342d148d8534114dc4581316510598419608681b1a610699c8cc023c268f3ba52b19744a63009a8366b1bad30ab4eaad506bceeb41c2d173⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible15Modes.m1554.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨21,
      wordBlock 18 60 0x6e205b9026e999bba2740cdd07476205d91378075e8857a469eb4c7ad72b02ead11ab481ad2a6bdaab40ced074b5112d481b540edd13b8076e11ab9112e485b9237302ecc2a73246cc99b3302d49d35303d85736285d8c09d0f176345ea1d7ab2abc2eaf586e15cb953333a2d58cf579476111d9947aa36b502af19ae4cab940b3281ccd875713 ++
      wordBlock 18 24 0xaf192d076d5c4b66896eb85d0f67ae76bceeb41c2dd54b856ee549cc2a331add4ac75753d8463619dd8e13674bd9e29b0a96c6a9b846⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible15Modes.m1554.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨22,
      wordBlock 18 60 0x9a83730a8cc6b75753d8463619dd9d2f678a0c99834810d2a452741520458d11644c624419214648d1a46a32668ed863da2949125d94989126aca9ad7330a9cc91b5033d4c0f56d1d8077611ad85736285d9a34342e148cc584419408681d1a1123c6694c0e5d1398c0b31aad5e5033610d6a864ca1a5723c2e94bc66a1d9aa373281d4a075713 ++
      wordBlock 18 17 0x23a60d5b5a3ce29aa266ac9cc2b75771d9d2750740d0b434ea1655233008f39a3cee9735a6300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible15Modes.m1554.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨24,
      wordBlock 18 60 0x5a20330a8d4d075773d8463619dd8e13674b2d0b8b4812ed84d50335bc4eb1a3ad713d614f6a956d155bc559035765166ca5a07569025a46b302ecc2a73246cc99b3302d40cf5244d4c0f56d1d8a176302d9a3766ca2d118ba6635110d67439110e4ca3aa35388155c4d58815a21731aad4bc757942d6a8d63335c4ce5024f0b93c665a1133361 ++
      wordBlock 18 17 0xeb8cd4d135374d8c0367492ee94d440359d8eb8d3ae7538804f2b5575356511595459d2d685c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible15Modes.m1554.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 18 30 0x5254e12e68923495aa31c4d185647199295b4a5714676868761cad8aa362aa58b29642f192a364c2e932a4942e2ae94c42b46079281d518cd474b870ba1cd6888d64233⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible15Modes.m2526.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨1,
      wordBlock 18 29 0x149535314212e68923495aa31c4d185647199295c88bda2a8d8aa82428092a364cea250b8979426c60ab182ae95181e4a0752c60518cd474b870ba1ca88735a4233⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible15Modes.m2526.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨3,
      wordBlock 18 41 0x1274c892364cd125c4897922ae90c52832c28cb1a32e291c164719926744a5712c664b591427051d254c2d531a21c2d88a962a998ab862c2d8b386423590bc6448892a264ac9930b4942e256b0c5aa4657129594b5861c2e8735a2235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible15Modes.m2526.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨7,
      wordBlock 18 33 0x95aa25e48c71331ccccb0b4585916564656d1c664a56d2d64519da1cad8aa362aa18b296403392b264cd226878a6352a874aba5310acc5aa318cd1c2e4a075463351d2e1c2e8735a4aca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible15Modes.m2526.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨8,
      wordBlock 18 31 0x14d5325e48c71331ccd1c664b1912c664b58d2d64501c210a88aa362aa5902a24488912a244ca250b895ac25e509a1e2a874aba5318cd195c4a075463351d2e1c2e8735a4a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible15Modes.m2526.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨9,
      wordBlock 18 30 0x86b9a248d31c4cc733471991c6e501c14840842a22a8d8aa962ac99122244a892a364ac9256b0971026878a6352ae94c42b318cd195c470b9281d518cd474b870ba1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible15Modes.m2526.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨10,
      wordBlock 18 33 0x2248893344979228460c52831c411c66501c1463551d254c2e8aa362a9d8aa962c25903ca44889132a4a8d92b264ca9250b895ac25c409a1e2a874aba5316a9195c498d61c2e8735a2a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible15Modes.m2526.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨11,
      wordBlock 18 35 0x9ba25354e248d256a8979226c6ca1182a86cc713440b916564656d295b4b58d4070850ba14a88686e1cd2883c62a258aa3640339122244a892a349710298d4aba5310acc5aa318cd281d518cd474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible15Modes.m2526.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨12,
      wordBlock 18 37 0x1274c86b9a248828460a7302a878aba431c4d1c66471b9263649d25295c4b1992d64501c210a88ab864033902a24488912a244ca92a264ac9256b0971026878c633465711c2e499c1463351d2e1a1e870ba1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible15Modes.m2526.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨13,
      wordBlock 18 34 0x26e8a248d256a8979226440c713461411858465511c2b4a10214a8870ae1cd28aa362aa18b2964033903ca4488912a24ac9256b09b182ac60aba5310acc633498d5281d4a565463351d2e4a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible15Modes.m2526.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨21,
      wordBlock 18 36 0x5254d4d5386b9a4c13300cccb0b461591954471991c6e475912d64500cd495b840ba12f688a1622a588b862a8d8aa7642f190bda44ca92a264a8d26878aa1d2ae94c42b316a9195c470b9281d870ba1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible15Modes.m2526.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨22,
      wordBlock 18 31 0x112605254e4c13300cd1c664b5914033509c14c68840ba1a1d8aa222a9d8aa962ca5900ae40339122095ac26c60aa1d2ac60aba5460791c2e4a0754c2b870ba1cd6888d64a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible15Modes.m2526.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨23,
      wordBlock 18 35 0xc91084b989910300cd102e461411c60475912d64500ad4233509c14840530b54c68840ba128086876228588b862a8d8aa662ca08b29642f192a364ac9256b09a1e2a874aba54a0761ca888bc64a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible15Modes.m2526.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨24,
      wordBlock 18 39 0xa58c52544c910531421ae69122644c92a460cb8a461191c50471991c6e48075223548d854840840ba10a88aa362ca090bc642f692a264a8d92b264cd2256b09a1e2a874c5aa460791c2e870ba1cd6888d62a1d92b2a4ca8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible15Modes.m2526.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨25,
      wordBlock 18 32 0x3244d12605254e248d28460c033471994233509c2102e842a2228088ac22a8d90ac242f192a364ac9933489b182a874aba5310acc5aa460791c2e4a0752c60870ba1cd692a224aca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible15Modes.m2526.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨26,
      wordBlock 18 39 0x112605354e4c1328460aba4300cd1c66471b922704a5712c664b58d2d64508cd4270530ba102e842a222a088ac222e18aa222aa190a0242b090bc64a1b92b2495ac26c60c5aa46079195c470b94c2b870ba1cd692a224c2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible15Modes.m2526.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨27,
      wordBlock 18 41 0x9ba23244d12605254d4c509132495aa3282ccb0b32e291850471411c604759128404b0b52d64501c14270842a21a1b88a1622b08aa362a9d8ab262ca0908d644889132a4a8d92b2495ac26c60aa1d2ac60aba5316a9281d4a5661ca8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible15Modes.m2526.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨49,
      wordBlock 18 37 0x1274c71226a676b244eccd1460591c6e499d1281b4a56d2c2d66151985c6617999926a275aa8d6ae75ada572649ca8da51ba94eea5b5a9c66a8bc6c4c9b140ac50ab14a9195c470b9281d4b585463351d2daba5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible15Modes.m2526.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨50,
      wordBlock 18 35 0x12b644a5719a6066e91a8406a961aa9d709c1c4a872a35cca8a51ba94eea54029528a5b5aa270a9402a918ab19ac270b11a2c4eab1422c528b334acd10460791c2e4a075463351d2daba572a229cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible15Modes.m2526.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

theorem span1554 : BetaIrreducible15Modes.m1554.Ranked models[3]! BetaPrefixes.p33 1 12 :=
  ((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))

theorem span2526 : BetaIrreducible15Modes.m2526.Ranked models[3]! BetaPrefixes.p332 0 19 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p332) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p332) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p332) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p332) input14 (by decide +kernel) h14))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p332) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p332) input16 (by decide +kernel) h16)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p332) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p332) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p332) input19 (by decide +kernel) h19))))).append ((((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p332) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p332) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p332) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p332) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p332) input24 (by decide +kernel) h24)))).append (((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p332) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p332) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p332) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p332) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p332) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible15Rows1
