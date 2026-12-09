module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows2

def input0 : Chunk := ⟨99,
      wordBlock 18 58 0x69162ac5cc8d734310d2dcda1ad6a971ada57214290f6a817acd12c4a831364c4dd31712cad6740add1c4b477166282965eb040ec510c8215905666951a1a56a1c1c8a8726aaa458a9182a4f1b14c312a8c4c43135cc8297276164179906e66161aaa1a41ba9468a71529c6cb04cec468c8a834173d0cc3473266eb1a8a0a54432759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m2574.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨101,
      wordBlock 18 60 0x68635a5a56a221aa74c62a3208dd22a34b33682b5aba46b6969ceaa744aa4c9b1326c4e9b1b2b1364c5c4b20adc8d932b61d02b74712d1d274b4b64119aaa96b2d690c6b040ec510c8a219056662a19b9468695a8b072221c8b07262aa4f1a94c2c530c4aa31310c9d859850a43ba9c54b04cf20b5c8cc326b1d04cf4330d1cca9510b34cb4288 ++
      wordBlock 18 5 0x1ad8d6963696f6c923599a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m2574.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨105,
      wordBlock 18 50 0x686b5ada5a43da96d6a9422ac64c4a831712d056f4749d2d2d98a0b14432308641599a5468695c87072221c9aaa435aa460a93c6a518b042ecd0ac4aa31310c4d7320a5c9a87414b641b9a09d6a261aaa1a41ba9468a7152c133c82774133d0cc3470a66eb1a8a0a5442cd32c9d674308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m2574.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨106,
      wordBlock 18 60 0x692d5a888a439a92d6c62a34153652a19992682b5aba46b696911ba540296d6a734a9ceaa93a6a508b1bcb115bc4d9320adc8d932b61d02b740b5d056f46b1d2d2dacb5b040f2085c8c23414366e51a8b06aac5c888722c1c98aa435a9518a9386a4f1b042ecd0ac4aa31318c9d85a09d6a261aa99a43bb209dc82d726b1d0ac3470ab33cb4308 ++
      wordBlock 18 4 0xa5b9a9ce26668ac4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m2574.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨108,
      wordBlock 18 57 0x29066c64a19992676519dac6ae71c2707266a9076a71929d2aab192cd12c44af1364c4dd31712c8d934712d1dc74b4b66181a085b1443171ac82172308d050f4b2b66e51c87072221c9aaa9182a470a9462c10bb11c2cd0ac4c431328c4d732761d0ca1905e68675a8986aa66c12bc82774173d1c299bac6a1829510c9d674308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m2574.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨112,
      wordBlock 18 60 0x8405a2c8dc8234199208d9044c911bca1226852a21616870561cea8807646f2c456f1528c5c4b1b5cc82b72918cad874488d14a34689d1dc4159506eb029638587a1a2b88a231510c5c6b228804e50139c04eb02561095c4259d125cc49aa8487a12a88b07642a8928cf1310c4ca3432888ac22c2590ac24a0bc82d7417390a224cf2c9d674288 ++
      wordBlock 18 6 0x8409a16260ad932b640567419aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m2574.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨113,
      wordBlock 18 60 0x66a845718435a241dc8d734310d14c3470205b5818d20656c1b5c096b445ad8407a12a084b1a14a885b5a1a1b8734a201d880d6228089bc6428091bca4a1b932b712a0c52a32300d0c0344a8d1c4b477106eb2161ec54432085ca283410304d7013ac095c425a5125ce12d68b0764a33c4aa3276188a822aa18b2974173d0cc347328b0d72759 ++
      wordBlock 18 11 0x4ad18409a14a092b441daa0ad702ba49120246f1cad9044d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m2574.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨114,
      wordBlock 18 60 0xc92972518d22c013a40656c1b5c0961425ad11bca10ee84a8214a8873aa22808b2b6403390a02448891b2b115bc4a831344c52a31918c6d732300ca4634508d1ac7474906eb21a2bc5c6b2085c8c2328a004eb024f109694494b126aa129884bba2af18b2764a339332b12a8c8297414b88a822a9990ac3209dc8a824288928ae4cf2c9d674308 ++
      wordBlock 18 9 0x214a0c528019a205bb819aa87276249d8b237208d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m2574.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨115,
      wordBlock 18 60 0x8b23718a8c82372930d22a349330654c199208e90258d0b69444e9116344953843ba12c684b9a14a885b5a1cad8734a1cea8b2b6448891bcb1300c52a31712c82b72749d122344a8d1ac74712056561a2b88a231510c8a23410304bb813940958448ea1262a4a33c4c432761d0aa222b08ab8642b09282f20b5c8cc341338b2d64288933cb4288 ++
      wordBlock 18 11 0x21a33ca22016f60ae9216f68738b248dcad93110305bb818ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m2574.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨116,
      wordBlock 18 60 0x858ba2ac18b2364af1c5cab208dc94634530d24cc19920ad66101e85b5a1c15870b61cd288a022a89912224c2d9334b1712c64432918d0c034508d1c4b4749056541bac8587a1a2b88a222699c5443171ac82172308d050c1394093c4259d1252c49aa8487a122e88a622af18b2771310c4ca3135cd052f209dc8cc34133d1c2a4288928af4308 ++
      wordBlock 18 9 0x32b4cca4202b9ccad70159d066a844f18435a1498⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m2574.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨117,
      wordBlock 18 60 0x8435a249d8b2371518c8237251804b9816d60654c199206d701d94096344943126484b4b8407a123684a0212e685b5a1a1b8734a2035888da228088b9a4280912224a1bc4d931918c8d932374ca4634508d1dc415958587a2288930d7171ac8c2025611252c497384b5a22988b2764a33c4c63414bc82772771d05cf470a8b0d64288c9d674308 ++
      wordBlock 18 9 0x2b74843982ba48738b2b640658c19a2115c44b73⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m2574.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨118,
      wordBlock 18 60 0xc5cab1928c92972518d054f4310d1aa7492b066481b9c076b025ad11524478a1254c4b4b84a0214a885b5a1a1b88a022ac98b2b6428092b264cadc4a0312a0c646320adc8a03411bd14a34712d1d241bac8587a1a2b8aaa642cec5443171aca28013940967425a58487a122e84b5a2c1dc82972318c9d87414bd0ca3472a88a822ca5c8a824a2b ++
      wordBlock 18 11 0x2b8c8738a46c9d1d4445518987b234c066aa10d68887a4a13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m2574.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨119,
      wordBlock 18 60 0xd14c3493306348195b06d7025ad116b614a885b5a1cad8b2b642809122246f292a264cadc456f12a0c52a31712c64431b5cc8c032918d056f4508d1c4b4749d2d2c1bacc5443171ac8c2328a004d7013ac093c425590969448f21252c49aa84aa212d688a622c9dc4d7320a5c9a8622a08aa662ca5c827722a0d04cf473290a224cf2c9d674308 ++
      wordBlock 18 13 0x214a0076ab1133066a844f18435a249d8b2364af1c823724a5c94632930⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m2574.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨120,
      wordBlock 18 60 0x8435a2c8dc62a3208dc946341530654c195b066481b5c0963446f21254e12e6852a216d68734a1cea900ce44889334b115bc52a31918c6d732300ca4634508d1ac74749056561a2b88a23171ac8217230804b5812ee04e5024f109564256184a6212a884b5a12ee88a622c9d928cf414b8aa662ae190ac3209dc8ac22cb590a224cf2c9d674308 ++
      wordBlock 18 6 0x843982ba48738b2b6405bb818ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m2574.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨121,
      wordBlock 18 60 0xc94634310d14c3492b0664823a409bc42da511524495312d2e101e84b1a12e685b5a1c158734a201d88bda26f18ab262c2d91b2a46f2930b7111bc54a31910c846f2300c9d272918d1c4b4749d2d2c1bac0a58e161e868af1510c5c6b410304e7013ac093c4259d0969448f21252e121e848ba2c1dc4c431328c9d874328c8cc34133d0cc24a2b ++
      wordBlock 18 13 0x2b8c0ae921ce2cad904551c8d3019aa8435a162e9284e4af1c5cab1928⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m2574.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨122,
      wordBlock 18 60 0x858981d920ad932b640567419aa115c61016858ba2c8dc5cab208dd0c4019928489a161690a024488c64432300ca4634508d14a34712d1dc4159506eb2161e868ae2288930d71510c5c6b2085c8c20139404eb02561095c4259d1252c4973126aa121e848ba22988b2764a33c4c431328c8c632761d1cab209dd05ce2c3590a224a2bc9d674308 ++
      wordBlock 18 1 0x21026⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m2574.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨123,
      wordBlock 18 60 0x8435a241dc8d7324a5d054c16d60654c195b066481b5c0963425ad11e2849928407a128085b5a1a1b8734a201d880d622368a86e2ac990a0244a891b2a4ac9932b64cd2c4a0312a0c52a32280c9d2740add056f44a8d1d27477106eb2161eca28013ac0956425611252c49738487a12a884b5a2c1d928cf12a8d052e22a08ab862ca58b0d72759 ++
      wordBlock 18 16 0xae3210e6c52801daa0ad702ba48738a46c9c5203475111547234c066a8457111ea84b73⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m2574.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨124,
      wordBlock 18 60 0xc94634113d22c3492b0664844c911bca10ee852a21616870561cea8b2b6403391bcb111bc4a831528c5c4b1910c82b7211bc9a272918d1a2746b1d1c48159506eb2161e868ae2288c5443171ac8217228804e7013ac093c4259d0969448f28485a12a88abc62c1d90aa24a339332b20a5c9a87432888a8242b09282f22a0c8ac24288933cb4288 ++
      wordBlock 18 6 0x8528019aa8405a2c8dc823724a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m2574.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨125,
      wordBlock 18 60 0x63aa10d6890762c8dc8237293005b5818d206d7023641132610ee85b5a1cad8734a1cea88076448891b2b10adc456f14a8c64432300c8d932b61d1a2747710a58e161e868ae2288c54432288d040c12d604bb8135c095642561095c448ca123a848f2125ce121e84b5a2c1d928cf42a888ac22c2590ac24a0bd05cf473290a224a2bc9d674288 ++
      wordBlock 18 7 0x21026858982b5c0ad931900cad9016ee⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m2574.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨140,
      wordBlock 18 57 0x1401327648cb13459992c0d5002f208d240b899102a460ab9c440b9201d4b0b5460ec4d931910c8d932b61d1a274712314411860530d7471a258b89b9429094a43529674c7aa328cd162e4b075480b520ad4870c4ca32761d1ca89528258589b9c314a1161649dc528584b0974173d0ac0951025878cb2b4597927594a1834288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m2574.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨141,
      wordBlock 18 60 0xcad9097aa32c4f235cd0c43470226440a01d2ae90c5ad3286d106e4656d201d4ad854771521014850c456f12a0c52a32173d02b74300d12a34712d1dc4c510334c91860c8217410329074a5a5314c0c7aa32ccd166e461a12c1d521a14870c4aa320a5c9d851656461611c544a1612c25c8a834173d0cc09510258789bac4597927594a1812c35 ++
      wordBlock 18 3 0x9da2240989d12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m2574.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨142,
      wordBlock 18 60 0x4b0352d5cc8234902e254009ba429420a9182ae90ada5318d9106e458d9195b46d711c64480d54749521014c2dc456f12a0c4d1314a8c6d73215bca46340b5d1ac7474925c691860c5c6b2085c8c20962e290d4a51829694c7aa328cd166e461a1482b520cd494bc4aa320a5c9a87414b31420cb0bd0ac3470a26eb0ca2b4a1812c35c9d674308 ++
      wordBlock 18 8 0x2768899a225e8899aa2a421200d4ad70c833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m2574.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨143,
      wordBlock 18 60 0x2ae314751cad90a1a532c4d2c0dc62a3208d240b89636264409ba429400a58d2ae90c58d31e49102e459d918404759120354ad852d6451d254840530b714a8c5c4b20adc84cf2b61d02b744a8d1d249a2b314412963c8a234103258b8a5a532ccd162e4a1c1482b520cd494bc4aa31310c4d53414b4614320b5c9ac74133d0cc09510328ad2c35 ++
      wordBlock 18 4 0x2768899a2480349d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m2574.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨144,
      wordBlock 18 60 0x276a92076cad70cb13c8234902e26440a5082a460ab9c440b9201d499d927494a1012c2d51d254840521431344c856f2749ca4632b59d1d24c510334c92c74c82172308258b89b94294c0a59d32ccd162e4a1c12c1d520ad4870c4c431328c4d732318d052c952825858c52845959185047153412bd04cf4330d1c2b4732254409bac32caf4308 ++
      wordBlock 18 6 0x4ad30a9084b5314013ca4209d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m2574.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨145,
      wordBlock 18 60 0x2ae31126651d44962628694c4354599b1153c8234950025e48a0352a460c79232c6d1676480752035509c1474951dc549435254f1b5cc85cf2364c8dd32b59cad874300d1d274771d2d2d1860530d72308254609b94290d4a51829694ca334b0754870c4d732761d052cc50831e2918584755127714a1612c25c8277417325879165e4a1812c35 ++
      wordBlock 18 6 0x2768899a2240991066266489d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m2574.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨146,
      wordBlock 18 60 0x45999414bd054f4310240b8991026460a58d2ae70aba444079106e4807527494a1012b614b0b52d6451d25481b521014953530b71280c644320adca4632b61d046f4280d1c4b474929878c51046181261ec82174b2b26e50a518459b92c1d520ad494bc4ca31354c82972761d052f4328254a0961626e70c52825440961e26eb0cb2b458792860 ++
      wordBlock 18 6 0x276889d922ae314751c8d30cb13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m2574.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨147,
      wordBlock 18 60 0x2a4209d122b6b52b5c25ea8cb13459992d5cc823499102a460aba42b694c5ad32c6d106e459d9184046d71267649d254749521414943c456f14a8ca4632b59d1d274b4b25c68c510334c91860c82172308d050ca518294c0a5a532ccd18684a1c14870c4aa31310c4d7320a531cc8cb0b4595b4133d0cc3470a254409bac49d652860c9d674308 ++
      wordBlock 18 1 0x9da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m2574.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨148,
      wordBlock 18 60 0x4b0352d5cc454f18a8c82374153240b8950025e48a5082a460aba42b694c792440b916364654d195b46d7120354ad852c2d51d27115bc52a31918c6d73215bc8d932918cad6740b5d0c0344a8d1ac74749d2d2c959525c689a2b4a58d4c35c5c6b2085d050c9b9429460a5a5328cd162e49d8548335252f12a8d052cc508d0ac3470a328ad2759 ++
      wordBlock 18 11 0x9da22668897a248034999227648ab8c4ad714751cad90a1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m2574.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨149,
      wordBlock 18 60 0x2ae314751cad272b64c8d30a1a532c4f4310240b899102a460ab9c2ae90ada5440b918404654d201d49d2528404ad852c2d51d254953c446f2918cad874749d2d2cc510334c9261e258b89b9429460a53029694c53032ccd162e4a1c12c1d520ad48705252f1310c4ca31354c9d874328254a0961631cc8c78a459591850d04cc951032cad161e ++
      wordBlock 18 6 0x2768899a2286352d4c276489daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m2574.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨150,
      wordBlock 18 56 0x2a4212d4c5004c9d9232c4d10164599b208d240b8a9182ae71102e480752b614b0b5474951dc71364c64432364d1d274b4b314411860530d72085258b89b9429094a43529674ca33458b92c1d520ad48705252f1328c9d874328d1ca89528258589b9c31c2916164a1612c25d05cc951025878cb2b4597927594a1834308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m2574.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2574 : BetaIrreducible4Modes.m2574.Ranked models[3]! BetaPrefixes.p331 35 65 :=
  (((((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows2
