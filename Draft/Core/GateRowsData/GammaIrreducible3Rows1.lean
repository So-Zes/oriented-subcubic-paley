module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible3Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible3Rows1

def input0 : Chunk := ⟨3,
      wordBlock 15 60 0x466a8e8144eaca482e50cce19b44098a911e26695cd2d3b2876b11302270806709c25a5cdaa20bc41b884f112e30a06160ca8199835386e70e0a205d413a82d509aa37050b0a661510aa995542ae66035c0b3825704ce1b845888ee5282e5c5cc6a28d05959358aca582e711a23c54b0b ++
      wordBlock 15 16 0x9b50aa92295c52d8e6d1dc2545cc6b28dc5948c099a5e3a5a75490cca224⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible3Modes.m418.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨7,
      wordBlock 15 60 0x444c8cd95722ca1594903b60b9417683570cda204c40b881b11b6339478996132c2880f102e3b2876b100ea03556b2ad86015c0338d951bc889716162eac6a70dce1c1438a871b0e76205d4e629dc5510aa995542ae65612ace58167182a38547328ee5282e5c5cc6a99d46971358cd2a ++
      wordBlock 15 36 0x32ac666ce2aa2b445c88b951bb285d5336aa8d632c2b386ed13b6294c5898b171c3a39b4a8b99da43b08cd919c2ca86048c0998163136754907aa1764332866d1122225⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible3Modes.m418.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨8,
      wordBlock 15 60 0x5136a27552daae486670cda206c46d8a911e22695cd2d403a80d5130227084e11bca5a5cdaa20bc41b884f112e30a06160ca8199838287150e361cec40ba827505aa13546e0a1614cc2c2559cb01ae059c12b82670dc22c4460a8ee52e2e6354cea28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 16 0x4e6aa562159c3738ee131aca371812313c75411122225466a8cd91d026b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible3Modes.m418.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨10,
      wordBlock 15 60 0x8d6d1e223c4cb08961334a269694a82dac6440c8c1b5c403a80d5378a9185b4b12a236546f2213c53a0a94175632a06660d4e1c1438a871b0e76205d426a8a8115822e046e09cc54cc2b99584ab396158437089d1142229445888c1531aa67510ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 34 0x11ba273550baa676036c2b686ed1426286c5298b131636384cb8999d04578a369654302475410bb219944488e8135826b655c8ac66076c176881b11b62a44672⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible3Modes.m418.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨14,
      wordBlock 15 60 0xad695adaea9e19bc7018e0b2a26789cf1ba26346068c5d4b5a96f584bda27b555b46b78eb4cd6b8ca9996332e6668cd305a74b5296b02e509cc13c6aa5694b129a25374a9835606b98d853b287654ecc1e2c4c6899317286e585cb1ba16b4a16982d335aa718773ae1a2e775530cee78a ++
      wordBlock 15 8 0xaeed9c375cdb0ed75ccf4b68bb5330⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible3Modes.m418.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨15,
      wordBlock 15 60 0xc70190333c6e81ad137a303462eb0a605cd205a54b90276c340cea40d6f1bb29a40b48d312e668cd305a74b5296b02e509d10baa1784542ce95a54c1ab035846b98d751aee3660ee0a64c5ca1b96172c6e60ace15a50b5066a9cd719ae71913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 19 0xd4a2bbb5951d331aa6f5cdb0ed7180f285e96bd62a2ed4cc299b5883b18375470cde19c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible3Modes.m418.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨17,
      wordBlock 15 60 0xad6d5e46c41dd52baa78e0b204e40cca81a26f44eea5bd616c91993334816952f6aa819d481b2277653242e48d60dcc4b995335817284e609d10baa178d542ce899d2b4ab035846c29d943b2a7660ee0a605dc13b943742d6942d305a66b5066a9cd719ae728b9d384ad63604f1c2678a ++
      wordBlock 15 13 0x6a5878dba50f4cc699bd537ae6da373ca5a4695502aa1d656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible3Modes.m418.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨21,
      wordBlock 15 60 0x605cd205a54b90276c340ce9225274a903765300ee244cd95a40b48d312e668cd4a5ac0b9427442ea85e113c6a79c4f3aa859d2b4a5895606b08d731aea35dc6cc1dc14b8a9817716264c5cc159c2b42d6942d419aa735c66b9c644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 19 0xcb89dd0d951b9a996334cdb0ea61dacc19a36d171a2ed4cdac41e19bc339911740d689b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible3Modes.m418.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨22,
      wordBlock 15 60 0xad6d620f0cde380c70590332a0681ad137a31752deaccd616c9199333daaa48949d2c81d913c03b8913242e48dcd94c1b989732a67284e609e113c6a79c4f3aa859d133a589614eca1d953b3077052e2a605dc13b8b13262e50dcc15a16b4a16982d335a831c615173c81b9e2b4616a5c ++
      wordBlock 15 16 0x754d5312b9b5cd4d287ae2f5cdb0ed68dcd501e52bd2da4694cda9c05656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible3Modes.m418.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨24,
      wordBlock 15 60 0xad6d63071c2e445ca899e273c6e81ad131a31752d5244a4e95b46b78e01dc4899b2b5a66b5c654ccb1997333466982d3a5a94b5817844f1a9e713ceaa5694b129a25374a9835606b98dc14b8a981771626344c98b94372c2e58dcc15a16b5066a9c61dce309d70dd54c33b90374616a5c ++
      wordBlock 15 17 0x3c6db2a1a615876b38068daeb99e94bd2da2ed48d29985380aa815512b2a56b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible3Modes.m418.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 15 60 0xa16748d295a52c4ab035846b98d791b0a7620ecc1dc14c0bb8b13222e4c5ca1b982b40d685ad285a83354e6acc22dc55a0b4b18d835b8725106ea3b04f62a361590ad2562dccc99a00b8027642f5aa0d9c3b08ad1192a525cd6aa3674812a00d7b1b127725306ee204c89b992b4016adc ++
      wordBlock 15 60 0xad295a5ac00dc93c1b9880b202664dd1b1a3775256a4b213c44b88af14e82eac6340ca8199835387050e561cec40ba83d509aa2e046e08e81398a9985442ac655ccace5625cca9998333466852d4a5ac0b9427442f089e353d6280d702ce0d5c37089d115222c4460a8ce51dca5c5cc6a ++
      wordBlock 15 60 0x52b0a865632b0ae66ccd6a5c213ba180e702ae17844c88c652a2e6155073a5e95406c21d993b9a9847714264cdca0b9d2b4ad10dc2adc5a50c49989635b075a10d8a325464c9ec146eaad85a42c5a990135686adce005d933d217a4b05aa1d9c44b889b1ec25254d68a3634ec29d9d404 ++
      wordBlock 15 57 0x195245c914362c4ab6080651b208cd946d3024696ce969d503aa485d911226b65136a96d5702ae45948c3b591238c07a5b03b60bb433688131ada3c44789961334b68bb5540ad6d604ac60619bc70190332a0689bd18ba96c88f15a82e2c6640d0e1c2c40ea84751b02631⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible3Modes.m420.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 15 60 0xa1674ad29625383ab035846b5a5731b023614ecc1dc14c0bb8b1320664c5ca1b982b42d68c5d285a83352d6a9c21d04660c0a189c3a5c75590b8219844428cc552eaae56442ce05a353542794cf4ba0744170881511aa359c78ba6634e06b29d6b3b02963132056542d139a31352eeb0d ++
      wordBlock 15 60 0xce1ba1775051653594cc3a1d72cb0da2e1755b0cc678b213c43b089714e82eac6278ca8199835387050e761d5040ba84d50cca2e0466a8dc1398a9985442ab815ccace5625cc88995333466a52d519ac0b9427442f089e353d2980d702ce0b9437088d713a22c4460a8ee51e225c5cc6a ++
      wordBlock 15 60 0xa66d4e02b5b58c0baa575530cde380c81b95033c4e78ad137a30352dea5cd6124270a76152e2c286558d4f213145ca9cd53b8285d5332ae61610b06a6252d4b9ca33981754d01aa159c3728b171dc25054b8898d733a285a5131a5675312ac1d614b303714f02d609cc58b8d0b262660c ++
      wordBlock 15 35 0x696915a26b48a53282e6949c16544b182c877119b2ca46048c4c189b42ec86751122330466ca26d65230ed6700d1b5aa03d2d81db05ce19b440988d111b6584d176⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible3Modes.m424.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 15 60 0xa1674ad29625383ab035846b5a5731b023614ecc1dc14c0bb8b1320664c5ca1b982b42d68c5d285a83352d6a9c21d04660c0a189c3a5c75590b8219844428cc552eaae56442ce05a353542794cf4ba0744170881511aa359c78ba6634e06b29d6b3b02963132056542d139a31352eeb0d ++
      wordBlock 15 60 0xaf276212c6a5d56c331910b2a5678bd039a213566eb1d213c43b089714e82eac6278ca8199835387050e761d5040ba84d50cca2e0466a8dc1398a9985442ab815ccace5625cc88995333466a52d519ac0b9427442f089e353d2980d702ce0b9437088d713a22c4460a8ee51e225c5cc6a ++
      wordBlock 15 60 0x45ca9cd542ea9995730b0858353aa678430ace1b9458b8ee1282a5c44c6b99d144c6b0a5981b8a7816b04e6342c9899c3742eea0a22b046a0b29981c31a872b8e8b20f042b088c51d0aa65563ab29987433016742d0a9a213ae57acd03c20d4442a8a9519ce345cb0da2e148c6980d673 ++
      wordBlock 15 33 0x26f564c52d226d5d911c918466ca369652302463410bb22244740a26d652346d81db0cda204c5488ce51ada584d176a66d866f2a0689b2a5c5850cab1a9e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible3Modes.m426.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span418 : GammaIrreducible3Modes.m418.Ranked models[2]! GammaPrefixes.p31 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9)))))

theorem span420 : GammaIrreducible3Modes.m420.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input10 (by decide +kernel) h10)

theorem span424 : GammaIrreducible3Modes.m424.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input11 (by decide +kernel) h11)

theorem span426 : GammaIrreducible3Modes.m426.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input12 (by decide +kernel) h12)


end Seven.GateBits.GammaIrreducible3Rows1
