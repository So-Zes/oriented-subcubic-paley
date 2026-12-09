module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible5Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible5Rows1

def input0 : Chunk := ⟨3,
      wordBlock 15 60 0x5732b275650c3708b1119aa3c448b394172cce63511992c226044c4c9a99373285c90cd277250b4a66952d42b488191ad23c64a0c9718466ca3696523026626cd2d9d2d3aa485cd0cda224466c9ad944daa5b59490cda204c46d8d631ada3c4cd2d28d05959358aca582e711a23c54b0b ++
      wordBlock 15 13 0x19503938754105aa42148b0917535aa8585330a88552c2aa1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible5Modes.m604.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨7,
      wordBlock 15 60 0x233254a4b08975130226264d4c9b993a5275450b9222246649cc93b9285a54b4ab896112ce281d90ad2206446c8d691e325064b8c98d933b0876919b28da5948c091813313674a8ea921764336889111323365136a9715722ca481db05da19b4409881b11b6358c78996126971358cd2a ++
      wordBlock 15 24 0x2c2c6058e0a1c5438d87270e76245d4ee2a88554caaa15732b095672c0b38ee5202a459c8ea94172e2e6754d0a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible5Modes.m604.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨8,
      wordBlock 15 60 0x54b0b09564ec37088d716223354788901522ce599cc6a99d534ad0b9277250b4a66952d2ae25844b38a076440c88d928326364cec21da466ca3696523024626cd2d9d2d3aa485cd0cda224466c9ad944daa5b54b8ab92076c336881b11b635b4d2d28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 23 0x8ad967246b520dc42788971214265c6978e0a1c5438d8754102ea135444a8e61212a45848baa16144ea998⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible5Modes.m604.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨10,
      wordBlock 15 60 0x8cd5202a45848ea961131aa6754d2821d24664a749529373274a5111285a54b4ab896112ce281d905d215a4374881911b235a4a0c98d933b0876919d28da5948c091d2d42ec889135b2a5c55c8b292076c0ee82ed1036236c6b68f132c2669690ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 16 0x25dc63b8cab42ec856d0dda3bb4d0d2eac6278d2a245d5662b095672c60a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible5Modes.m604.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨14,
      wordBlock 15 60 0xb4a76cc6ea9e344d0b5a66b52d6a9cd589b273686ed4260d6ce0da35b5437286e60e89ad335a70b5316ac2d8c5c13d8b1b1a36546d13da319876b38068d0d501c603ae47948f4b68bb5330a7015502b2956b6b181754b0cde380ca819e2744c68c0d4b7ac258773ae1a2e775530cee78a ++
      wordBlock 15 8 0x78d4f4a5ea15374ab035ad2b98d853⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible5Modes.m604.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨15,
      wordBlock 15 60 0xbaa39317305670ad419aa735ce6c9cda15b4376a132236706e60dd11baa3794744d699ad4c5ab0b63171a3640eca8d983b3876b0e61dac8919c033847180f291e96d176a6614cda9c05812b181754b0cde380c81395073c4e89bd181ac25913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 3 0xc4babb8dc14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible5Modes.m604.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨17,
      wordBlock 15 60 0xd4b5aa735ce6c9cd93bb4376a1306b6256c88da35b5437286e60dd11baa37946f4ae85ad135a66b5956b5adc55c0bd827b387689ed4bdac3991233806708d1a1a36b5407948f295e96d336a7015502b295656ad6d754b0cde380c81395033c4e89bd4b7ac2e8b9d384ad63604f1c2678a ++
      wordBlock 15 15 0xd9b9cc13a2178d4f285ea15581ac235e06c08dc14c81991773c66a0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible5Modes.m604.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨21,
      wordBlock 15 60 0xad695dc6c59db31baa38177462ea5ad719ae7364e6d426446ce0dcc1ba237546f28ea62d655b02b6316e0adc55c68d903b2a3660ece1dac39876b2246708d1b5d723ca4a2ed4cdab295812b185754b0cde409ca839e2744deb09644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 11 0x141570873cecb2a5ae65897354671d4f3aa859d383⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible5Modes.m604.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨22,
      wordBlock 15 60 0xd335a833686ed4260d6c4ad9c1b46b6a86e50dcc1baa37946f4ae85ad135a66b5316b2ad6b5b02b6316e0adc55c0bd827b387689ed4bdac39876b2246700d1a1a36b54075c8f295e96d336a7015502b295656ad6d604ac615d52c3378e032a0689bd4b7ac2dc615173c81b9e2b4616a5c ++
      wordBlock 15 16 0x7304eb89e113c6a79c4f3a9ea15853b2a7694ed99dc14b8a98b132066982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible5Modes.m604.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨24,
      wordBlock 15 60 0xae635e06d2a5ac1b66371531a2660acf1ba96b5626c9cda1b44d699ad385a98b5616b2ad815b18b7056e2ae09ec58d8d1b2a3689e61dac8919c0346d6a80e301d723ca47a5b45da9985380aa81594ab5b5812b181630b1c06540cf13a2634606b0961dce309d70dd54c33b90374616a5c ++
      wordBlock 15 10 0x2cc06b08654cda99e113c6a79d4f4a6a60d581⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible5Modes.m604.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 15 60 0x55c0b3956b040b3899115c22d447889167232247448f095912e2c8d495292b525ea4dcc9d2942e49dc942d295a54b4b56a07640f485690bd235a4af499d843b48cd91ab2ca4696ce969d5242bc85d90cda6b654b6ab9165240ed81eb05da35b4789961334b48af20f583565e456b14acc ++
      wordBlock 15 19 0x666cd29a3764d4d14b63874d0d225c4cb8bab18e833206660ea8205d473091752b82998⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible5Modes.m606.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 15 60 0x91d12a2e5644b8b9a944664a0c95a92c225c44bd4981130326864d889b993a2274a50b92222446498c93b92832584510323464a8c991933b0876919b23566048c0d189b3a2a74b4ea921764336889111a23365136b292076c176866d10263474789961334b51d041ab8a90a06a11a4acc ++
      wordBlock 15 29 0x109b554704da276c50d99db3434b8b1756313c6870d4e1c14393873b0ea82135466aa661510aba186e113a22d446328e951e2241948c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible5Modes.m606.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨3,
      wordBlock 15 60 0x8b111e22445c8b394e72a2e5c5ccab23325064a949819343274a50ad222252b4a9696112d5a8569103234646b494192a32646119b28da5948c0d189b34b674b4ea9215e4336889119b26b65136a96d6524336881311b634746b68f1334b48af1cac4740ac663391791363299c940d4cac ++
      wordBlock 15 14 0xe291c55594642b8ca819903aa081d509aa7315442ae860c5c46b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible5Modes.m606.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨7,
      wordBlock 15 60 0x971731a8b08971130226064d0c9b113732744511122324c6499893b9283254c4b089631440c88591a325064a8c9859323267610ed233651b4b2918123034626ce8a9d5242ec866d1122234466ca26d531aae4594903b60bb4336881310a6236c68e8f132c24c6823a08a9050a540d4234 ++
      wordBlock 15 10 0xb8b189e38588cd550cac6559cb11ae4194a8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible5Modes.m606.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨8,
      wordBlock 15 60 0x58cab396039c0b388d713a2459ca7399564664c089d294444998942d295a54c4b0896312d5a81d908b215a442c8d6930b0876919b28da5948c09189b34b674b4ea9215e4336889119b26b65136a96d531aae481db0cda214c46d8d6d34b48af18d03958ac6633914292f226c653394cac ++
      wordBlock 15 9 0x2ce48a5a7050e6a1d50466aa5614cc2ae0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible5Modes.m606.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨10,
      wordBlock 15 60 0x899115c22c44788905522ce4644ac8971730aa63511a92b525844bd498113a5285c911126624ee4a98963140ec81e908b215a42f488591ad257a4c2c99d843b48d5946d2ca46048e96a17644489ad9531aae4594903b607ac176885311b635b4789961334b4c6820f5835650a56b14acc ++
      wordBlock 15 26 0xc299ced46ec9a993bb406d86ed1c3a676912e24284cb8e0a1c2c39a873b117825705442ab81632ace55ac102ce1b8446b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible5Modes.m606.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨14,
      wordBlock 15 60 0xad69614ecc9daf4b6038177066e15ac99b943742d695ad4b5b2136ad3aa379474c16c62dc55ba0b9c3b4436b0e61dace01a22b5407180eb91e523d2da2ed4c1a9c05540aca55adac605d52c3378e032a06789d107a30352deb09660cf58abc8d883c88bab318d5b883a1eb51170af6306 ++
      wordBlock 15 18 0x1e763cedaeed654aea86b99d736c59995333666a52d6a5bd4bd29a167464e95a52f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible5Modes.m606.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨15,
      wordBlock 15 60 0xb6236cc6e0a5d11c19b941750e6a9cd919b273682ed4a6346ce8dcc1baa37746f28e89ad335a98b5416c62dd05c13d853b2a7674ed13dac39876b2246700ce81c603ca47a5b45da9835336a701604ac605d52c3378e03204e548cf13a26f4606b09660d48d340d6acc63577457183668e ++
      wordBlock 15 10 0x1d525950d733ae6de94d611ac635cc6c08db01⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible5Modes.m606.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨17,
      wordBlock 15 60 0xd539b23364e6d42dab4c1ad855b1a368d6e10dc55b9837486ea8ddd1bca3795741d689ad335a8eb5956b3adc55c23d8c7b1a36546d13dac7991233806740d115a36b5407948f2b1e96d336a7015502b295672ad6d754b0cde380c81395033c4e89bd4b7ac66bc8e445d03551170af668e ++
      wordBlock 15 19 0xc4b9ca13a217a52f50a95a5581ae63664ed39db31c23b90333466842d285a83350e6a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible5Modes.m606.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨21,
      wordBlock 15 60 0xac635cc6c08d853b5a96c46d98dd11c4399033286e68cd439aa736466c9cda1bb529835b1a36746d1addd1bca3a1ab44d699ad655b1ab735704f614eca9d9d3b44f6b0e61dac8919d0346d75c8f2928bb5336aca5604ac685d52c33790272a46789d137ac25a14d234d034e98ee8ae68e ++
      wordBlock 15 15 0x175433c46998d433aa6f5cceb9b6444d989b3537a17054f0a9e355431⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible5Modes.m606.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨22,
      wordBlock 15 60 0xd539b27368eed42dab4c1ad855b38368d6e10dc55b9837486f2ae83ad0d5a26b4cd6a3ad655aceb6356e2adcd5c23d8c7b1a36546d13dac79876b2246700d115a36b54075c8f2b1e96d336a7015502b295672ad6d604ac685d52c3378e032a0689bd4b7ac65a14d791c88ae98ea22e15e ++
      wordBlock 15 18 0x33c0e843615cc4b9b573a627844f18ac21da43b663735308ee642d085a50b4ad6a5a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible5Modes.m606.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨24,
      wordBlock 15 60 0xad696046c29daf4b6037052e6a60cdc99b9437462e94268d6f28ea62d655b1ab7156e6add05c50d951b343670ed10dac39876b2246700d1b5aa038c075c8f291e96d176a60d4e02aa05652ad6d604ac6058d0c70195033c4e883d181ac2598334297ac5620f56631ab7106e98e87ae306 ++
      wordBlock 15 14 0x2e095c52c31793232c4366a7054e989e153c6a7a5343d297a5611⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible5Modes.m606.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 15 60 0x61d0ce0da35b8c475caf28e076433188191ad2586cd2ea2e14cd6aa15655b18b755b0cc6381ca8d9e2f44f6b0e21d04660c0a189c3a5c75590b8219844428cc552eaae56442ce05a353542794cf4ba0744170881511aa359c78ba6634e06b29d6b3b02963132056542d139a31352eeb0d ++
      wordBlock 15 60 0x88d711b635b47888f132c26696d176a66d4e02aa05652ad695adac08d812b181754b0cde380c81390332a06789d137a303462ea5ad4b7ac2490893292732908922d25726cd6da8dbc1c80c916923b2d2adac5b66bb27b6876d46233251a8b29981134ba74a50b922224d66a27152d2ca6 ++
      wordBlock 15 51 0xa661598c66a916723a25c5d8b3c5899434b2aaca3961c54a4dcca85a856933b0876919b28da5948c09189b313c696ce969d503aa485d90cda224466a8cd935b289b54b6ab815722ca461dac889912354075c8f291e94bd2d81db05da19b4409⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible5Modes.m612.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 15 60 0xa30b5056e5ae0c6c41d9978a2a965a34d69a79451acb4618ae381d76430e965334d68a35550bae5860f1c467992aa05a78d76279951c0b4d58a3382276530e22535cd72a3075046e5a60c5c4199968a089799365299694112d726306e28dd35c20c95d932d2862d455ba6b851b187669e ++
      wordBlock 15 60 0x7948f4b5ea140ed82ed062e19b440988db15c233546b68f13202a459c8e8961334b68bb5214a66d4e02aa05652ad6d5e06c0958b3b181694ed625b31baa5866f1c06409c8bb95033c4e80ad137a30352deac4d613b273686ed422aa25a64d74a79a51c4b4c98a1b82376570e325364d74 ++
      wordBlock 15 60 0x4ee4a1694502c22596ae389cc1baa385690c225064b2b99d95316aa8dc55c68d8e3338710ed22ac466c90a132e273051b4b291812313663a0d2d9c9c3a5a7549072a1764336889119b2398484291752b826b65136a96d5722b315948c3b5912332e6700d1b5aa0366a6d4cde05c603ae4 ++
      wordBlock 15 35 0x5859612ca0b37369dda09b4ced21dc5d58d4e1d54433a9cc5672b12e784505ce5c5cc6aa167755302ee60ad4185174d29a6a651670cba68694502a525844b2f1b99⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible5Modes.m622.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span604 : GammaIrreducible5Modes.m604.Ranked models[2]! GammaPrefixes.p31 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9)))))

theorem span606 : GammaIrreducible5Modes.m606.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input15 (by decide +kernel) h15)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input21 (by decide +kernel) h21)))))

theorem span612 : GammaIrreducible5Modes.m612.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input22 (by decide +kernel) h22)

theorem span622 : GammaIrreducible5Modes.m622.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input23 (by decide +kernel) h23)


end Seven.GateBits.GammaIrreducible5Rows1
