module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRowsData.Suffix22111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible7Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible7Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xaa1171b2e68e0b5c23584af142e2a0c6078dd33446732ce999d44a9115b22e466814ddaa6034ed6a1314b62c4e6090c241c2639b4752aeed6148c2d9952b301a66f5048a241548b0486120c5239daca019b204c90a0198d931b47122e256102cc90a1b3436aa26544ec2d385b3191b1b5 ++
      wordBlock 15 60 0x2a065420ac295ac2c1c58d4b8817322f2a6878d119b1a3718983931aa6744ea2a07942328505286a56560aac2b58c0b1b16b1b05e6152c6b1c233850710ae655ccd3a607532ee31dd14235850b0a8216342f2943d288e5444a99959d3056615cca999c5417a83a50f2a257511aa74d503 ++
      wordBlock 15 32 0x2f18b545dcd4ae2ba579dd0a9015b55090a5adc2438747364ea15d48c29085bd5366a79551aaa417132e6762a9c6b38db3381e722cec7a243591942b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible7Modes.m780.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0xc50d8c1b188668ecd525444a8a95902b225864b0d17192e3c68a4d161ba9375698653af286250c6a5814b12c325868b1c963ab045610ce189c31b9a07346eaaddd4bbab85190a3a1644a2994592aae5564cf5a08b441aa6854d5aa2371d6e7a5cf5c1078d231a7671eceb59d7ae3a671a ++
      wordBlock 15 60 0x334481191a63595810b13469676963285250d4a8295a92f225e88d0c9b0336326e8d31926464ce4a069421a95a5a98b58983ab0ab6356e10dc44399074c6ea31dd1c21e84690a1a17a4a8c95992b466164c859959335683ad0cea1eb447aa22d460a9915416e6add15c157847b0af6163 ++
      wordBlock 15 33 0x3a62ba23a20c81aa02b64e8d221dd13da2803d4982b68d91ab8c17347254e710ce99a4435a66b596346e1c9cd5d063a1ab53d6a8ce115c29d8ab31af1103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible7Modes.m788.check models[1]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0xb8c57357055e11ec2bd8a1b1836310cd526cb132cb18674d332ca861dd34c28b9a68a8895912c325868b8c971e34526ea4dd5a75a4ebca1896192c3458e4b1d5821b04570c4e18dcd039a375590a32514ca2c95572ab267a4cf5a20d5342a6ad511aa2b71cb146628ec6918d3b38ce71e ++
      wordBlock 15 60 0x7134e966042c22089a32b8e574cca2a59d51a6e966334cd65a58ca1494352a0a56a4bc897a234326c0cd8c9ba34c649919339274e5034a0ad421a95a58c4b58983ab0ab632ac6adc21b8837110e641d3a3a8c7747087a11a428685e92a325664c2c990b32b283ad0cea1eb447aa305505 ++
      wordBlock 15 27 0xc63a871dd0cc2ab9a89ecad508ad9d8a835b1b08e7357418ea7ae115c6bc440ca04179a334481191a626515020b5556ba3595⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible7Modes.m794.check models[1]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 41 0x141150450830d81a6294c8d28d260d4c8528525414b191a19374698c93a7281a5086b0b211a4286943330b266a95152b2a5868b0f171a37569d79431a9635868b0d563a428e859d28b2554ccf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible7Modes.m796.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 15 38 0x250f19a0469d021626815a02e0c68d132326625056a1ca10f422c85590b42642a6725086b0b16314234951930b265615102b205654b0f171a34566eb13af29635868b1d2144428c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible7Modes.m796.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 15 35 0x4418cd14aec2e0c991a1684c85999850a4bc8a67252b4b58a14342f494332b30a8815912c325c68d149ba9375898653aca75a50c0a58961aac72859928a661accf4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible7Modes.m796.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 15 37 0x1106334081191a4408589a05464ad0170636066c45323266250e4a521622c2ac85a12a0e642cc8c2e226c653392c62951932b0aca971a2e3c6eb13aca96358eb0b3a555ccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible7Modes.m796.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 15 38 0x2179110346990218a1a9b034c529d894a42d4c5ab5321666614292b525c44d8ca95a5ac50a1a17a4acc99aa5440ac896192c3c6ea4dd6261e4eb29d694b12c3585110b32514ccf4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible7Modes.m796.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 15 37 0x4c159956668d0234083841c5464d819b114c8d087a1164a8398345414b19171136326e8d319274e5086b0b211a4c2c2a225454aca961a2e346ead3aca86352c0b0d61444aa9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible7Modes.m796.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 15 38 0x31ba64a9d234d65696769637356e9d2831d0cea9eb746b08ae163c6bd9aa58d5b84374c743d6a82dcd5c2bd8a1b34738637344e68dd54d046a2075346a8adc74c10b840f147634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible7Modes.m796.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 15 42 0x1c2d5c6cb9a1a469acaba6ba59d51574b1b1957111433aa3ae163c5598d7983ab8437320e98dd46511ea88b5322e31611ec60d9d39822b08570c4e681d565045a08d441aa685510b9e58a231a6675e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible7Modes.m796.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 15 42 0x1d4754c5aa11646ae8860b5c2b58dd35a66b596b234b3b4b1308e70e54356a7adcccc6219aa73b150f5a991718ae6ae11ec50d9a39c3038627344eaa5dd4bbaca08d441aa68d510b8e5841b1a6671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible7Modes.m796.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨21,
      wordBlock 15 38 0x2a3ad519c63d9c1983ab0ab7106e641d465075a23d5116a645c62c157847b1836360ce22e181c3139a07556eeb2822d046a20d5342a88dc74b9e5820f042e103c5118d2338d6759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible7Modes.m796.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨22,
      wordBlock 15 44 0x613ce66a895d508aa536442e8860b5c2338567488695ad633ad335b1b591a5994b3b4b1b8887157433a86ad4f5b999858f1886686cec4c2adc41d0f5c50d9a39842b0867344eaa6a6adcf4c2078a231a46719⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible7Modes.m796.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨24,
      wordBlock 15 43 0xf68a93a5446aa1154a6e366374cd11a469acae9637110e6add3a5063a22b5466e82dd1ac22b853b188635ecd52c2adc21bba3aa0b82af0af6711ce9ce689cd1baa9a0874416a88d515b8e9820f144634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible7Modes.m796.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 15 60 0x3768981932f27695046a1214b5ac4c5ae8c13984ab8487364e9b1dda429085bd32d666d504ea2475366a905cdaba6582571486699ce459da4a0295102b2a5878bd91a2b36466eb130f275950c0a58d61aad6c610ac6d5c304288859d28ae554cad999e5411a86f54d1b9e585af1906691 ++
      wordBlock 15 60 0xb1b5841b1476569d2c7ac8ca841b03371898393a8a8505286c179c2838887334e9d1d4cc2a0858d3056642cce2a19d44aea74d508b8d982d7095e163c6e99cc880319233b6a80191272b6b649cd255eda3db5800b125692756daadbd648f24ae923d6d7adb0a0a95202b6a5c88bcd1b2b ++
      wordBlock 15 11 0x1640ec8d6306c90ba40d841b3b46b2b41169675515⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible7Modes.m802.check models[1]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x580ab13182738487140e6c9dda420e85210b7a548ccdaa18d448ea2854d9aa41736b04ae143c5218db33916769280a5440aca961e2e345ec8d159bac4c3c9d654302963586ab1d1823308570c0e241cd13aa97759081a1444aa9986b440ea2454d1aa2171d2e796288c6418d3338d6759 ++
      wordBlock 15 60 0xac9d636b0b4e569d6465420ac29b03371899193a8a85060bcc2d58cab99a75330a82511cc15990b338a82f50cea25753a6a845c6cc16b84af0b1e2a0c6218dd33991005200c6488c91a0064498893992734917b6b00160034491892b4932b6f6922d6d65054b911a0336566ed13b4a823 ++
      wordBlock 15 9 0x11b542d6b5ad8da33b4792b037a56f50da⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible7Modes.m804.check models[1]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 15 56 0x44c7123a255911e2f1c5e58c8d1b1c37326e8503aa2744ca29d293b92c5558cab1b16aaad65815712a654ccaa395c7328a6554cd499d85408b899b1d4ce69d2d4222c66951b32b8a8195062e2a99d14232d6385070a165674ca999565414ad497915086b58a1434acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible7Modes.m827.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨1,
      wordBlock 15 57 0x274d50bd03d2141448e8959133254d4ceb223c56a0bc7179632066440cc81b0c363889191b0285050b4a5616362d555acb0a12150448589112b2e571ccaa99a856a8b899b1d4ce6a572546ccd62a065418b8a9b1e37406e8933a2748508cb181631cace4ce4a10e17a4a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible7Modes.m827.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨3,
      wordBlock 15 58 0x226540f2856b2b8a65415012f2c6640d861b1c374281d513022744ce29d293a8ab5958cab1b214242a0890b1222254cca299a85408ad51ba55088a57163342f1995c56b0bc8179536346e8133a26754e98a115423295958c10a165444a8e99a25c44d8ca67252b4b58a17a4cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible7Modes.m827.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨7,
      wordBlock 15 56 0x502a5e58c0d190332346e30dcc9ba1405680d50af27515698b056055c0f594472a2e565cc2a99a933b0a1515022b545c4cbc99b1d374a98cd3a5a95c5acd0bc650eca8d2856540cad61715343498d54af4232846b0a0e142c2f2959d30aca8295a94e9ca0696b142f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible7Modes.m827.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨8,
      wordBlock 15 51 0x9dd13bacca899d64078a14191046c0a0614a82d6584610a8216342e085e112162644acb99a850a8bc99b1d4e96a5716174a8d985c56acad617102e2a6868d0f27484e98a0794af2d6385e5286a5444a8e2a0a58c8dd1a6324e9d0a1a5464cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible7Modes.m827.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨9,
      wordBlock 15 58 0x13ba29518033120e37acaa0281050a0a8415852f2c6440d861b1c374280ad0af23604c229d4540828185acb03d6118428485410b1a17044c88da3288e5659633363a6e95319a95c5acd0a06178cacd28565c553a4295e5852b0ae5674cab99a13344a1495052b5268665464cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible7Modes.m827.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨10,
      wordBlock 15 58 0xad7277458411b20a0414282a025614c0d1b0c36386e850af274a4ea2a04140c2d555acb088214242a085690b1a1784488895313226154ca299c450a8a811ba552b8b0b96b34281959b30ba6574cd62f2a6868d0f1b1a503ca56617aca88951d32a666815a92c645c45319274e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible7Modes.m827.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨11,
      wordBlock 15 56 0x322664553a6a95d320680d5307274a5030b5556b2c2e085e113223794a8b98453288a1515022b545c4cbc99b1d374a98cd3a5ac2e85e32876546cc2e995d3358a8195ab2e2a6868d0f2819503cb0a6141c28585e50bd65674c2b995250a4a82963234326e8d40d295a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible7Modes.m827.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨12,
      wordBlock 15 54 0x13ba2d6195405020a14150132346c30d8e202b42bc9d45408294381570a1216342f089111322551cacb99453350a8116332f2698cd3a5a95c5acd0a06178942b2b5656b0d8d274c5032a5796b1c28395112b3a615cca999a050a4b889a1936329d394ad2d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible7Modes.m827.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨13,
      wordBlock 15 58 0x2162c2e22a106440d86203546c09d454a82958582ab5556b2c0ab85410ad22444a8b95c7308a6154ca299c450a8a8115aa2c665e4cd0e9b1d374a98cd3a5a95c85032874a8195ab2e205c54d0d1ba24c6a9d214acac2b5ac108ca141c28585e50bd665595052e226c6540d4a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible7Modes.m827.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨21,
      wordBlock 15 53 0x191a403c81d5308a6514ea2b1556aac01e81572872545cc1599445408b899b1d4c669d2d40e2c6684632a36617142b2858540ca8315ab2b5858d0b1a971536346c7931a2675508aa1194aca95e5ac708d6141c285943d32aca829a194e9cb58a11a4c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible7Modes.m827.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨22,
      wordBlock 15 53 0x26502f2ca06160aac55805708c214242a0890b122250e4c1598545408ad517132f266e95319a84452b8b0ba50eca8d985c50b0a8315ab2c6a5c40d0d1a1e363c6e8931aa6754e909d3140f284558c0b5821194235850b286a5444c2b2a0a6e8d3194a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible7Modes.m827.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨23,
      wordBlock 15 57 0x19159822407881a991036189846118428485411222511cc15363a6e95339a74b5088a5716b34231943b2a36617142b285858d0b8817152f206878dd026344c6a99d53a4274c5032a079422a84652bcb0a5615ac6058c6b58e11aca88985330aca829a194e9ca10e6164cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible7Modes.m827.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

theorem span780 : AlphaIrreducible7Modes.m780.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span788 : AlphaIrreducible7Modes.m788.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span794 : AlphaIrreducible7Modes.m794.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input2 (by decide +kernel) h2)

theorem span796 : AlphaIrreducible7Modes.m796.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14)))))

theorem span802 : AlphaIrreducible7Modes.m802.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input15 (by decide +kernel) h15)

theorem span804 : AlphaIrreducible7Modes.m804.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input16 (by decide +kernel) h16)

theorem span827 : AlphaIrreducible7Modes.m827.Ranked models[1]! AlphaPrefixes.p32 0 13 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29)))))


end Seven.GateBits.AlphaIrreducible7Rows0
