module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible21Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible21Rows17

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x5a409691a5a569695b5b1116d4c5b571b02e6c199b1ad6e201b9aa6ea05baa16ed85bba1740cdd073741d9d84076201d91376649d993769d1db9478075e08d78275e19d7a101e91a7a669ea447a971ea8cac0bab066ac3bab440ad2a6b4e9ad402b501af18abc64af38abd02af6aad033b41dad0f6b444ed133b5102e01db846ee485b9336e500 ++
      wordBlock 18 33 0x1eb5bad6a6b5adaf2b6e19db9036e58dbb429362e4d99937614f0a93c2d4f5893da2558c55636559d956d155d455813560cd59035644d59435654d5c445715166ca59d29681a5a06d6840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible21Modes.m847.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x1654c59921664c635c1933465851963468c21a32869021a568695b1a66a32268c8ba32808ca1a32c68cb9a3a818ea863ae18ed863c2a8f2b63cea8f6aa528094bd252f696a065ad196bc65d9498a026a1b9a8726a899ab266acc9ad326c8dac0bab066ac1bab0eead2a6b500af38abd2ab40ced073b43dad440b5402dc54b7652e01db846ee48d ++
      wordBlock 18 27 0x69589b276b42db51c2e40db9322ec8dbb332eccd0c91832660cb1833660d3a435a90d6b438c20e608524414d10537414e5054f11550459031644c5943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible21Modes.m847.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x7a109e8807a669ea5c7aa31eb4c7ad71eb8c7ae72b02eac19ab06eac3bab440ad206b4a9ad306b500ad406bce2af3aabd02af4aad033b43dad133b5102d4c1b53c6d500b7112dc54b7652e01db9102e48db9336eccacc0bb30adcc91b3266cca033286ccc033306ccd933366cda0736a9d40cf5113d45cf5374d5ac756d1d8277611bd8d1366ca ++
      wordBlock 18 27 0x1eb5baf6b6e518b9476e58dd58db56d6d5bdb57166c1b9b1ad6ed85bba16ee91d0737610dd88076649d99376911da7476a05e01d78235e09d78675e840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible21Modes.m847.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0x19334654919614658d1a30868ca1a468695a1a56c699a8c89a32468c99a32868cb9a3a818ea863ae18ed863c2d8f2b63ce28f3aa3da28f6aa524494a0252f494bda5a3396a065ad196bc65cd4976526a1b9a8726a899ab326c8d9b32b302ecc2b730aecc91b3266cca033364cdaa73761d45cf5244d4a135300d5c475751d5dc7601dd8277670a ++
      wordBlock 18 26 0x9b037372ad5c5b63180c99832e60cd9834e90d6a435ad0e30839020e60852f614e5054f11550459031644c59431654c599318910634418d7064c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible21Modes.m847.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x39414e58539634e6ca39c08e78a3a86ceb1b3ae30eb9c4d8b936664dd8538404f0b53c644f5893daa558d9567655b4556f155dc55813560cd58405650d5953571515d9459b29674959d29681a5a06d68405a469695a5a56d6c1dcc2b730aecc91b3266cca033286ccc033364cdd875113d45cf5274d4c0356f1d5c475712d8077609dd8477615b ++
      wordBlock 18 23 0x156f65a52d6c5cccd835310d8c60b4812d2a4b5002d6b4b62e2dea8bba135204d500358d8da3336c0cdb1336e50e41d39234e500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible21Modes.m847.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x31e28c7aa32c2d1756460691c14471511c6c475511d5c4a56d2c644b591460a518a9467651d39482b521ce121e84aba1c1c8735622348a8862a998aa862af18b396423690bda4a0b92b249656299d8aa64319d8ca7345ab91cad4b295468951a394cad86c6e1d12874562b1b8b47496d626d70a6f132d2d2da5536aa1b5c92d2e4daa26870c632 ++
      wordBlock 18 11 0xa4f531b251d92526ae135e8ad90a51d2a8c4aba3310a4c732⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible21Modes.m1576.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x84d7a236690ea0c508314a0c588316b4c70a45d59185847571295b4b591474e521cd4c6a88b8242a890ac24a0b928ce4cad933a8a465299d8aa63311c0ca734b2954888522a14cad84c7a1d1288c6094a825b589b5c312a116d645c591910466411d94476b129184b69546ca86d721d94876b222708b696427092d2c9716470b12c65870b222f0 ++
      wordBlock 18 5 0x22d9d293c0c4e84666149a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible21Modes.m1576.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x4b0752c25518d9474951dc9494a8487a12ae870b61cec8aa662c1d8b0962ca58b3964a8992b264cea251a0965629180a470299d8c47045ab91cad4b295468951a394cad84c421d1288c62433025b589b5c2ad64ab6131320c6ca31d2916d64634119104765126f14a46146ca536aa1b5c876521dac8ad864270936a89716298c4aa192ae854672 ++
      wordBlock 18 9 0x22d6425e48ab992ae90c508316a4c70a458b9195a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible21Modes.m1576.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 54 0x293c0c4e846661299888dc24370316b527715252e4cea25958a4752a990c4704b29548a884c7a1b1b88c624b0b934a894a825b58ab6131220c4c831b28ca8b32d2d16d645c5919904765129184b69546f2876b223608ad862c658b696427025c58ab19316a119584a5612c65519ca1cac88bc242f092a2d1cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible21Modes.m1576.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 60 0x316a5162e465412c254b591463651dca121e873b222a088ac222f48aa862c1d8b0962ce5908da42b092b264cad472b52ca552221488b522a2131086c6e231890cc24b0b252a096d626d70a6f12ad84c48831520c6ca31bc8ca8b32d2d16d6464411d94476b126f14a4614daa876521dac88d822b618ae864b4b936a8aa192ae8519584a5621cd4 ++
      wordBlock 18 11 0xcb732909495582ad91478a25e48a4352ae64aba4310b4c528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible21Modes.m1576.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨10,
      wordBlock 18 60 0x314a0c62a31cc8c7aa32e2d181a465411c54471b11d544b0952d6451d3948738487a1c1c888d222a088ac22a1b8aa662aa1908da42a890ac24a0b928cc9656299d8aa632a990c676329cd26b14a261488884c621d128745623308b47494a826d70c4a832a2d19184a4612da5536aa1b5c88d822b618b6964b4b936a8ab19465611c2c530aa4a8b ++
      wordBlock 18 14 0x294d61b1392ccd49ab84d7a1d5c876b64370256b4979229074a7312ae8cc508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible21Modes.m1576.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨14,
      wordBlock 18 60 0x6644dcb0ba764accad4b59148735252d99926664da09d6aa65c076702b5c87372a269c54a71b29d15a846ea135a9476ace5b1326c4cd45ab91cad49ac52ca551a25468e532b590d66ab85aaf1703d5cac9a7552a15eb052d16d649bc52da564079902e668719b5c68075aa19700ae901ea40baada5b00aec1abb30aacdaa498c54632a83d6915e ++
      wordBlock 18 1 0x19912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible21Modes.m1576.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨15,
      wordBlock 18 60 0x51d394833521cd494b66a71a19d68695c1ada53a2c4e8b1422c5284a2612ca55222148a8532b590ee683d9c0f672321c8ca723c29d5ca857aad64b05cd16d645c5918d0464411918466411d944b69546ca64079902e644799910664619a1c66d71c02b700cdcb4ba407a902ea52a29c2ca76b2ada5b00aec033b1222c4a8b16a1c073a81d6ac65 ++
      wordBlock 18 3 0x1470a7052d4636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible21Modes.m1576.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨16,
      wordBlock 18 57 0x1cb0b530b5c08b726a2c133b1335488b532b590ee6ab85c0f572b26915ba856ea559a9582a561b052ec17345b591910464611990476511dac49bc529184b695901e640b9991066461995868075a9186ac65ab5972d2e901ea42ba94a8a56a29daca8076a035ab696c0abb12211958498c52c65642b99990681d5c0aba83d51cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible21Modes.m1576.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 18 60 0x51d2547725252999926a161c0ad721c9ca89a51a2a076a847aa470b01dac468b14a11cad49ac52ca551a25468e532b5a8f0703d9c8ca72b26a559a9586ad64b1526cd4a45b591716464411918473511d94476b14daa64079902e66441991866d71a01d6a865ab59a407a9d94a76b2a01da80d6cdaa519c990ae6ae86911ea7352c4c866341a0f5 ++
      wordBlock 18 2 0xb12b52c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible21Modes.m1576.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨18,
      wordBlock 18 60 0x66d6da1354a1c12c25520cd4c6a66649999368695aa996aa85cb8ba91c2a4f0b04cec4e8b33a918a84a26148886435990ee683d9a8f0a456ea15ba9586c17345b5917164634119184a4612da551b294daa64479991068075a0356a461ab19700adc03372d2e94a8a8076a035ab696c02bb00cec0abb06aec488b36a919584a5614672702ad98d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible21Modes.m1576.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨19,
      wordBlock 18 60 0x642adaa646ae65aba4a71b29cecb01dac133b1326c528b332accea4a2614888522ad98d266b51aae16abc5c8f272b26a15ea9566a561ab5911910464611dac49bc5291851b2946f2536a9901e640b9915e66441991866561a9186ac65c02b700cdcb4ba407a902ea52a29d94a76b2c033b02aecdaa470b1295851d29aba1701cdc0aba7352915e ++
      wordBlock 18 7 0x1c933b16a519504b1912d64520cd4873⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible21Modes.m1576.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨20,
      wordBlock 18 60 0x5252990ad682d5a8706ae91c87072221c8a872e2e9cd2a73b29d12a846ea135a9476c075b04cec468b1326ccca4a2614888522a14cad66349aaf172329c8f272b269d54a7572a559a9586cd4a473511d94476b126f14b695a01d680d5a11d6ad85c02b700ce94a8a76b2a035ab696c02bb1221474a530a99990681d5aba1706aea075a84751cac ++
      wordBlock 18 5 0x1195a4a1c12d64520cd4870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible21Modes.m1576.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 18 60 0x536b5195051d259b9c68195a0b568695aa996aa85c870726a294e8a847ac133b13a2c528b34a926b1522a14cad643b9a0f66a3c1c0f672321c8caa456ea15ba9566a560a9586c17345b591716464411990476511dac4a4612da564479991866561cb4ba52a295a8a72b29d94a76b119584b195a075702adca8ba447aa075ab196c4c8472b2c548 ++
      wordBlock 18 3 0x19b1372621470a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible21Modes.m1576.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 18 60 0x68275aba4a446eace5b1326c4cdb14a2cccab33a91cad4a2612ca552221488b66349aaf1703d9c8f272b26915ba856ea559a9586ad64b052ec173b352916d6464411d94476b126f14a46146ca536a9901e640b9991066461995868075a9186a865ab61a407a902ea52a29d94a76b2a01db02aec4a84656126314a56190ae6ae85ca8ba83d6c548 ++
      wordBlock 18 3 0x1c933530b5909e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible21Modes.m1576.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 18 60 0x521c199926ae65aba4721c2a076a83daa460a91c2a4f0b01dac133b1422ccca643b9a8f06abc5c0f672329cac9a7572a559ab592c54945c5918d0464411cd4476511dac49bc529184b69546ca536a9911e66441991866d71a01d680d5ab61700adc033a7652a01da80d6ada5b00aec033b30aacdaa519c9474a6ae85c1aba447a9cd4a847598d0 ++
      wordBlock 18 5 0x1cb49460692c2551d254833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible21Modes.m1576.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 18 60 0x465411c54499d92c644b591474e521cd90ab6664999936a991aaa1701d9c0b3721cdcb8ba71529c6ca84d6c133b142126b14a2614888a7552a559a958519104646129184b6954daa64079902e645799910664619a1c68075a03568475ab19700adc03372d2e901ea52a29c2ca8076a035ab696c02bb06aec488b36a91c2c701cdc0abb01ce915e ++
      wordBlock 18 2 0x724cd9913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible21Modes.m1576.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 18 60 0x520cd48705252990ad66661a0b56ae65aba4706b5c87372221c9a8a734a9cecb01aec4c9b33a928985222148a8532b598d26abc5c8ca723c9cac9a857aa561ab592c14bb1526cd4a466411d9449bc52da551b29901e640b9915e668719b5c6ad85c02ba407a902ea56a29c2ca72b2ada5b00aec033b16a2cdaa4b195aba1701ce9cd4a81d6915e ++
      wordBlock 18 6 0x6abd1195b4a1c12d64518d94772⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible21Modes.m1576.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 18 60 0x4b095909e66261a09d6a1c1aa99701d5c0ad721c1c888722a1cb8ba71529d12a7456a05da846ea460a9476ace5b01d6c133b1335289851a25468e522214cad6435990ee6ab85aaf1703d5cac945b591d9449bc52da5536a9901e68075aa19a407a90aea52a295a8a7652a035ab696c02bb00cec1abb30aacdaa498c52c65518c99990a8475a0f5 ++
      wordBlock 18 7 0x1291b51cc999126644d1c2d471512870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible21Modes.m1576.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨27,
      wordBlock 18 60 0x702b5c87372a26912ea9182ac64ab396c06bb01dac4f0b14a2cc6ab332acd2a472b526b14b295468951a394cad64359a8f06ab85aaf1703d5c8ca723c9cac9a75529d5ca857aad64b052ec17345b5919104646126f14a461901e640b9911e645799910664619a1c68075a0356a461aa19700ae901ea80d6c02b519c990aea83d6c07366342915e ++
      wordBlock 18 10 0xa5161470aab095195b4b59148335252d4c2d6aa65c06b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible21Modes.m1576.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨42,
      wordBlock 18 60 0xa764815ad0656c19920664c22f608d902366093d442f61132444cd1252c49ab84aba12d6870521cad873562aa18abc62ca5908da42f6928ce4a8992b2690d6a7152a11ba84d6a51dab192ace5b01aec076b1334122e060682234090d4281b120ce1b1b8744a4b0b934aaa15eab592c14bb05ce1b5c8b6964daaa40ba90aeab6962a19a8476915e ++
      wordBlock 18 3 0x2a063112344873⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible21Modes.m1576.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨43,
      wordBlock 18 59 0x2c4ad0656c1998093c044f01252e12d686a724cad9332a4ceaa847ac06bb14a0121e048b8181b088d8281b84c7a1d1288c624d2aa857aad64b052ec173052a01910089c02918109c04488112a21d94876b22260889c22c658b696427092d2e94a8a70b29d94ab696c488b12a018d00664022f01132045a88687222f0a447aa075b1322915e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible21Modes.m1576.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨44,
      wordBlock 18 59 0x13580666024f50958444cd126a222f68aa8690d6a7152a065b11c2c528088d8241d090c42435108d84429110b6131084c62233092c2e915ba5562a559a9586c14b064402260089c02918109c04488112a21d94889c223608b1962da5909c24b4ba407a902ea42ba94a8a7652ada5b02aec488056a01958066421cac8a866a075a83d62b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible21Modes.m1576.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨45,
      wordBlock 18 60 0x93d444f0116a4494a873b22a998b0962ca58b3964a8992b264c2d932b6905ea41ba9468a81daa11ea91c2a518ab396c470b13c2c508b31a8121e050b42236090742431090d4442984c42131e8744a4330934aa9d5ca9586ad64b1526cd4a064401918089c02918109c21b5c876b22260889c22b618ae864270936aa902ea42b822f0a447ac4c8 ++
      wordBlock 18 12 0x121a025991123444ad8764a4d4aa764ac036b12b413940664823a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible21Modes.m1576.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨46,
      wordBlock 18 58 0x876b69d9204d6019920664c494b84b5a1a1b88a8222b08a86e2aa19332a4ceaa435aa076a83daa470b04cecc6a050b4181a0606c241d090d4482b120ce131686c6e1d128745623308b4764b0b934aa915ba9566a561b052c14a8089802918109c044a8889c22da5909c24b4b936aa94a8a80d6ada5b06ac195808d8044c892a2e911e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible21Modes.m1576.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span847 : BetaIrreducible21Modes.m847.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span1576 : BetaIrreducible21Modes.m1576.Ranked models[3]! BetaPrefixes.p331 0 25 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible21Rows17
