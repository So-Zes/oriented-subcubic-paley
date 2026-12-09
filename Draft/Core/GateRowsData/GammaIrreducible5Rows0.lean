module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible5Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible5Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x6356c811ab4388374c6f4960b74234889b1ec65664caca1eb4ec2a22d696b00574570af6306c8039a3b46c6a4b22dc55a0b4b18d835b8725106ea3b04f62a361590ad2562dccc99a00b8027642f5aa0d9c3b08ad1192a525cd6aa3674812a00d7b1b127725306ee204c89b992b4016adc ++
      wordBlock 15 60 0x866d1026236c5488ce51ada3c4cb099a5b45da91a5336a7015502b2956b6af23604ac41d8c0baa5866f1c06409ca819e2740d689bd181a96f5666b092ad25a44d6ca7b251b4b4898b5bb23876929326b651b5b92b837b103664e21ba50a4bc89893363275a90d9a3264ce4a06956e2d62 ++
      wordBlock 15 60 0xae63614ee0a660ad419aa71e565672d6324378b089890373286d5190277250b4b08a0b5c2b4889128326765691ce1da9308af119b28da5948c09189b31a0696ce561d2d3aa483d50bb2224466c8e8135b289b54b6ab9158caca461dac8919c0342968dae301d723ca47a5b03b60bb41ab ++
      wordBlock 15 9 0x112e38288175652ba2178d501ae059cb0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible5Modes.m574.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x88d72e2e63510e9233253a4a94979136326e64e94a172433499c93b9285a5334a9696b140ec82e90ad21ba46b4959932b267610ed23364674b291a5b3a5a75490b9a17643369ad952daae4594903b607741768d6d1e26584cd2d21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 8 0x22bc5d58c4f1a9c426a8cd5672c1ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible5Modes.m580.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 15 60 0x94172c225c5cd2829d254a4b08979130226264d4c9b19373274a4ea8a22246649cc93b9281a5844b58a11a42b488191ad23c64a0c971932b0876919b233a6048c09989b3a5474b4ea921764336889111323365136b292076c176866d1026358c789961334b50cea3304d62ab861984d2a ++
      wordBlock 15 18 0x21bb470e8f1a4578bab181635387050e9423a05330ab81672c0b38357102e2744788⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible5Modes.m580.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨3,
      wordBlock 15 60 0x5732b2861b845488b1131a88cc94292c225e44c08989935326e650b9219a4ee4a1694cd2a5a5ac508d215a440c8d691e325064b8c9958466ca3696523026626cd2d9d2d3aa485cd0cda224466c9ad944daa5b59490cda204c46d8d631ada3c4cd2d28d05959358aca582e711a23c54b0b ++
      wordBlock 15 8 0x3738754104ea135466a8e814cc2a58⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible5Modes.m580.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨7,
      wordBlock 15 60 0x2c225e44c08989935326c64dcc9d293aa2888919927324ee4a06942d2a5a55c4b0896712d628569103223646b494192b325c64c6c995933b0876919b28da5948c091813313674a8ea921764336889111323365136a9715722ca481db05da19b4409881b11b6358c78996126971358cd2a ++
      wordBlock 15 32 0x29da666d1bb299b86ed13b4897115e2eac6e70e0a1c54395873b102ea0f54ee2aa8558cab99584ab396059c1ab8e151cca3b94a0b971731aa6751529⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible5Modes.m580.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨8,
      wordBlock 15 60 0x584ab3961b845488b11182a3b9478898d533aa695a7725034a1694cd2a5a55c4b0896712d6281d908d2206446c94192b326364cec21da466ca3696523024626cd2d9d2d3aa485cd0cda224466c9ad944daa5b54b8ab92076c336881b11b635b4d2d28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 34 0xd4f152d35366e6d05b22a6456c9cd95122ce420bc41b884f10ec225c5940c2c189e32a06660d2f1c1438a871b0e761d5040ba84d5112a33546e08e814cc2a58⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible5Modes.m580.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨10,
      wordBlock 15 60 0x99d534a0874919929d254a4bc89b19373274a511126725034a16952d2ae25844b38a0ba423485690dd2206446c8d6928325664c6c995933b0876919d28da5948c091d2d42ec889135b2a5c55c8b292076c0ee82ed1036236c6b68f132c2669690ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 24 0x31ac655951143768b1b1a3a3bb4ced22bc5d58c4f1a9c38a884d519aab9959cb15222c4460a8d611e225844c6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible5Modes.m580.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨14,
      wordBlock 15 60 0xae635e46c29ea5ad539ab31835b1ab6706d1adaa1b9437306e98e87ad135a66b4e16a62d585b18b745704f615ec58d8d1b2a3668ed13da319876b38068d0d501c603ae47948f4b68bb5330a7015502b2956b6b181754b0cde380ca819e2744c68c0d4b7ac258773ae1a2e775530cee78a ++
      wordBlock 15 1 0x3c6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible5Modes.m580.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨15,
      wordBlock 15 60 0xcb0b982b3c6681ad419aa735856b9c6446e20dcc1ba237546f28e87ad135a98b5616c62dd15c2bd8c1b1a3640eca8d983b3876b0e61dac8919c033847180f291e96d176a6614cda9c05812b181754b0cde380c81395073c4e89bd181ac25913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 3 0x15ad2bb8dc14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible5Modes.m580.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨17,
      wordBlock 15 60 0x60d6c4ad8d5b22368d6d50dc41b9437306e88dd31baa37946f4ae85ad135a66b5116b2ad6b5b8ab745702f609ec60d9a3b387689ed4bdac3991233806708d1a1a36b5407948f295e96d336a7015502b295656ad6d754b0cde380c81395033c4e89bd4b7ac2e8b9d384ad63604f1c2678a ++
      wordBlock 15 19 0xe885e353ca17ac55606b08d791b023650eca9dc14c81994373c66942d419a96b54e6b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible5Modes.m580.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨21,
      wordBlock 15 60 0xd0b5a50b52d6accd615ae335ce32236706e20dcc1ba237546f28e87ad445a98b5956c0ad8c5b82b71570af6306c68d903b2a3660ece1dac39876b2246708d1b5d723ca4a2ed4cdab295812b185754b0cde409ca839e2744deb09644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 14 0x19a335296b02f3aa859d2c4ad695dc6c41d983baa38177222e4c5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible5Modes.m580.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨22,
      wordBlock 15 60 0x6256ce0da35b8837286e60dd31baa37946f4ae85ad135a66b5116a62d655ad6b6056c62dc15b8ab745702f609ec60d9a3b387689ed4bdac39876b2246700d1a1a36b54075c8f295e96d336a7015502b295656ad6d604ac615d52c3378e032a0689bd4b7ac2dc615173c81b9e2b4616a5c ++
      wordBlock 15 23 0xe892b9b5950654ccc19cc13c2278d4f3a9eb15333b2a7660ee0a5c54baa782772066942d335a833566306b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible5Modes.m580.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨24,
      wordBlock 15 60 0xb1837052e2a660ad0b5a83352d6a9cd59944d699ad385a88b5316ac2d655b02b6316e0adc55ba2b827b0af62c6c68d951b347689e61dac8919c0346d6a80e301d723ca47a5b45da9985380aa81594ab5b5812b181630b1c06540cf13a2634606b0961dce309d70dd54c33b90374616a5c ++
      wordBlock 15 11 0xe892ca85c12654cf1a9e7552b4ab035ad2b98d791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible5Modes.m580.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 15 60 0x6356c811ab4388374c6f4960b74234889b1ec65664caca1eb4ec2a22d696b00574570af6306c8039a3b46c6a4b22dc55a0b4b18d835b8725106ea3b04f62a361590ad2562dccc99a00b8027642f5aa0d9c3b08ad1192a525cd6aa3674812a00d7b1b127725306ee204c89b992b4016adc ++
      wordBlock 15 60 0x61dac89198333806852d1b5aa038c075c8f291e96bd6281db05da0d5c336881311b62a446728d6d1e26584cd2da2ed48d299b5380aa81594ab5b5791b025620ec605d52c3378e03204e445ca819e2740d689bd181a96f5666b0921ba50a4bc89893363275a90d9a3264ce4a06956e2d62 ++
      wordBlock 15 60 0x233255b8c089896373274a50b921b144448c953b928dd54b4d5b9d51bca37a4303b20b543b38819112e35a4ceca3634eceb2ad694b8ab83731a3670ed13da3775256b0e21da45788cd946d2ca46048c4d98d034b672b0e969d5241ea85d90cda224466c8e8135b289b54b6ab9158caca4 ++
      wordBlock 15 26 0xe08aa228c185c58e6a23765742b196276c7368e952a2cd4e1c144e62a885672c06b88d7182a5c5cc6a3a2aa98e34710dc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible5Modes.m582.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 15 60 0x61d0ce0da35b8c475caf28e076433188191ad2586cd2ea2e14cd6aa15655b18b755b0cc6381ca8d9e2f44f6b0e21d04660c0a189c3a5c75590b8219844428cc552eaae56442ce05a353542794cf4ba0744170881511aa359c78ba6634e06b29d6b3b02963132056542d139a31352eeb0d ++
      wordBlock 15 60 0x55c8b291876b2226448d501aa338c075c8f291e94bd2d81db05ca0bb4336881311ae236c6b68f111e26584cd2da2ed4cda9c05383aa81594ab5a56b6b023604ac605d52c3378e03204e40cca819e2744de8c0d18ba96b52deb09233251a8b29981134ba74a50b922224d66a27152d2ca6 ++
      wordBlock 15 60 0x2caa696935a2ca3961d34a4b08979130386e64e57223147429dc942d2b1d5844b589835b1ab7306e98dd51c234856910aa2a54a0c959932b267650f5a26b5316e2add15c13d857b1a3668ece1c43b48cd946d2ca4626cc4f1a5b3a5a7540ea921764336889119aa3364d6ca26d52daae0 ++
      wordBlock 15 19 0x6e6d17227768b131dda67691a942b503d0bab299859cb13a22a44588971756071626942⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible5Modes.m588.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 15 60 0xa2ab55d6ea2e18ec73d9e18875989a3aaa867919a2ae36440d515e96417588d31e3a9c356b2b0219023461ea59233c6040e9621754440a9659c33469794503ae20446b2a6695946c61e545d135ac30a34965134b29ac944d2ca261d6e30dd71c334961934b28bad545baab867b1c3678e ++
      wordBlock 15 60 0x7948f4a9e96c0ed82e705da1984336881311a2236c6b68f131e2a584cb0b9a5534b68b9d176a66d4e029c25540aa83594ab58d6b6b025604ec605d52baa9866f0cee380c7099027206e540cf139e2b44de8c0d185a96f52e6b0928b259a4d28a6a25164b269871b8eb75870cb259a4d0c ++
      wordBlock 15 60 0x5844c1adb51398375470ad2475ca0c99d944d6a62da51b669715704f6346ce1db26b6866d4521da43b88cd946828da5948b2b18123136696cd2e1d2d3aa475510bb219b433a889119823364d629ad944c289b54b6ab855722ca4594ac3b58773224644cd1b5aa035417180e309d70bae4 ++
      wordBlock 15 46 0x82da0b6825b202c90a14e82eac6a70e0a24214e62a661510ace56cd4e50a1b8460a90152e2e63552b4ab036cc6e0a62c4cc15a16b64e6d42233a604d0b9a22668d103ba206d330d1304e78a949611373295d53b9285a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible5Modes.m596.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x4e62acc55ccace580d706ae29445708ee523a25c5cc6a29d254a4bc89b19373299c93b9285a5334b58a15a4374959932b267610ed23364674b291a5b3a5a75490b9a17643369ad952daae4594903b607741768d6d1e26584cd2d21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 21 0x237446ec9a9955240f589db14a6296c68e8e131cc6686909e22bc5d58c741a9c39d884d51b823a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible5Modes.m598.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 15 60 0x89d114a22c4460a8e151cca3b9480b9167282e5c5cd0a285253a4a9496112f226a64d8c9b994e649dc940d2c225ac508d215a4a0c971932b0876919b233a6048c09989b3a5474b4ea921764336889111323365136b292076c176866d1026358c789961334b50cea3304d62ab861984d2a ++
      wordBlock 15 18 0xccdc70e99da4578997139c2eac6a70dce1c1445c08e611d0299859cb02ce0d5c328⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible5Modes.m598.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨3,
      wordBlock 15 60 0x4ae09a85510aaa15732b2760d5c3708ae1162233548b3966731a8a1496112f226a64dcca6724ee4a1694cd2d6284690ad25064b8c9958466ca3696523026626cd2d9d2d3aa485cd0cda224466c9ad944daa5b59490cda204c46d8d631ada3c4cd2d28d05959358aca582e711a23c54b0b ++
      wordBlock 15 22 0x89691ab34a6745502f112e265c5160b37185035386e70e4e1cac40ba82d509aa37047308e8122c245d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible5Modes.m598.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨7,
      wordBlock 15 60 0x584ab3960d5c80b91672e2e6754d0a2a525844ba8979135326c64dcca7324ee4a06942d2c2259c4b58a11a42b494192b325c64c6c995933b0876919b28da5948c091813313674a8ea921764336889111323365136a9715722ca481db05da19b4409881b11b6358c78996126971358cd2a ++
      wordBlock 15 6 0x9971c54484a91753b8aaa1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible5Modes.m598.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨8,
      wordBlock 15 60 0x593ab3960d5c3708ae116223054772901522ce4754b33971731aa67526724ee4a06942d299a5844b3896b1423494192b326364cec21da466ca3696523024626cd2d9d2d3aa485cd0cda224466c9ad944daa5b54b8ab92076c336881b11b635b4d2d28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 17 0x22a6456c9a9939b432e20dc44b8a2c1a543828817505aa0f546e091754cc2c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible5Modes.m598.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨10,
      wordBlock 15 60 0x584ab39619443708ae1182a40548b091d123aa6354cea29d254a4bc89b19373299c940d285a5844b38a11a42b486e928325664c6c995933b0876919d28da5948c091d2d42ec889135b2a5c55c8b292076c0ee82ed1036236c6b68f132c2669690ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 15 0xa3ca17623768a5b1a3a686975633306a70e0a1c54393883d522eab31⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible5Modes.m598.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨14,
      wordBlock 15 60 0xaf23614eca9db31ba898d13286e58dcf05a66b54e6ac4d599b2736a2306b6356e50dcc1ba63a1eb44d6a62d585ba2b827b0af62c6c68d9a39876b38068d0d501c603ae47948f4b68bb5330a7015502b2956b6b181754b0cde380ca819e2744c68c0d4b7ac258773ae1a2e775530cee78a ++
      wordBlock 15 12 0xaeeda66f5cdb2a665ccd3a5a94b9827582f1aa9ba5731⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible5Modes.m598.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨15,
      wordBlock 15 60 0xc73994372c2e58dcc15a06b4a16a0cd539ae335ce6c9cda1bb5098d5b8837306e88dd51d0f5a26b5316ac2dd15c2bd8c1b1a3660ece1cc3b591233806708e301e525176a6614cda9c05812b181754b0cde380c81395073c4e89bd181ac25913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 16 0x69d163432c46781625cccb9a14ba21a4694ad2a60d571ac235dc6e0a618d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible5Modes.m598.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨17,
      wordBlock 15 60 0xcf05a16b4a16982d335a83354e6b8cd739b277686ed4260d6c4ad8d5b8837286e60dd11ba63754742d689ad445b8ab745702f609ec60d9a3b38732246708d1a1a36b5407948f295e96d336a7015502b295656ad6d754b0cde380c81395033c4e89bd4b7ac2e8b9d384ad63604f1c2678a ++
      wordBlock 15 18 0x282ad950625cd0a5ca13a2178d544ce91a52b4ab035846bc0d953b4a76ccf1ce650d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible5Modes.m598.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨21,
      wordBlock 15 60 0xb8298177162639cc8bba06b42d6a0cd539ab335c66b9cd939b42b6a131ab7106e60dd11baa3a1eb5116a62dc15b8ab857b1836346cc1d9c39876b2246708d1b5d723ca4a2ed4cdab295812b185754b0cde409ca839e2744deb09644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 18 0x1e765772d732d0a5b353ce279d542ce91a52b4aae35846b98d751aee35e46c59db31⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible5Modes.m598.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨22,
      wordBlock 15 60 0xc589943740d685ad285a66b5666c9dda1ac1ad895b1ab7106e50dcc1ba63754742d687ad135a88b5316e0adc55ba2b817b04f6306cd1d9c39876b2246700d1a1a36b54075c8f295e96d336a7015502b295656ad6d604ac615d52c3378e032a0689bd4b7ac2dc615173c81b9e2b4616a5c ++
      wordBlock 15 12 0xa6e18e632c469987844f1a9e755234b0a7654ed99e05d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible5Modes.m598.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨24,
      wordBlock 15 60 0xaf236cc6e0a5c54ba898177286e58dcc15a06b42d6a0cd539ab3364e6d0da1eb44d6a22d4c5ab0b7056e2add15c13d857b1636346cd1cc3b5912338068dad501d723ca47a5b45da9985380aa81594ab5b5812b181630b1c06540cf13a2634606b0961dce309d70dd54c33b90374616a5c ++
      wordBlock 15 17 0x5156aae1634b2c4b2a669d2d4a5b3538ea7582f089e353ceaa4694ad2ac0d731⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible5Modes.m598.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 15 60 0x466a9cc55702b3159cb0ac2235c66a8f112e2e635119929d254a4dcc9d2942e49dc942d299a54b503b20ba42b486e91ad267610ed23364674b291a5b3a5a75490b9a17643369ad952daae4594903b607741768d6d1e26584cd2d21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 11 0x754d1722ae68b131dda676cd0d2eac6278d4e1c9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible5Modes.m604.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 15 60 0x901522ce4744a0b96112e2e6854d2829d254a4b08975130226264d4c9b993a5275450b9222246649cc93b92c228569103235a478c94192e30876919b233a6048c09989b3a5474b4ea921764336889111323365136b292076c176866d1026358c789961334b50cea3304d62ab861984d2a ++
      wordBlock 15 17 0x112e265c4e70b0b181637387050e4e22e05330ab81672c0b389d114a23054788⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible5Modes.m604.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span574 : GammaIrreducible5Modes.m574.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span580 : GammaIrreducible5Modes.m580.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12)))))

theorem span582 : GammaIrreducible5Modes.m582.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input13 (by decide +kernel) h13)

theorem span588 : GammaIrreducible5Modes.m588.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input14 (by decide +kernel) h14)

theorem span596 : GammaIrreducible5Modes.m596.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input15 (by decide +kernel) h15)

theorem span598 : GammaIrreducible5Modes.m598.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input21 (by decide +kernel) h21)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input24 (by decide +kernel) h24))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input25 (by decide +kernel) h25).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input27 (by decide +kernel) h27)))))

theorem span604 : GammaIrreducible5Modes.m604.Ranked models[2]! GammaPrefixes.p31 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input29 (by decide +kernel) h29))


end Seven.GateBits.GammaIrreducible5Rows0
