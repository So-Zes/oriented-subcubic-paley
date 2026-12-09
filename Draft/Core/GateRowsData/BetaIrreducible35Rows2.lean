module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible35Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible35Rows2

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0xc437b116bc99c742300634019580664022f01132045a8868721c2c872b21cd488ac222f08a8662a998aa862c258b29642f09282e4a8bc42bb111ec457b1716c827720b5c847722a0c8ac32360c9ac740abd04af4133d1c2b4732d1d2818db08ed828db10ed8456d8724a2adbc5a4b2324d05b423b086b721c948888222308ab66423092b2f468a ++
      wordBlock 18 24 0x6460195b08bd842f68b6964236930b64daac40bb402b86a722ce5c5d5b2135d02cc18d306368232008ed04448115344569872562a61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible35Modes.m830.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x254a095a8258589a1c26e70a6312ac64c508316a0c70a31cc91616461411958470b11c54471b127714a1612c254b195467251d294c2ac42bb115ec5c5b209dc82d722a0c8ac32330c9ac740abd04cf43302ac90c7b6519254d6dc5a4b2324d05b4a7b12ac851810c5a5b2175250a0979626c70c42831ec91818475b128184b597215dc8c83416b ++
      wordBlock 18 21 0x9a1b4656d295b4b697211bc89c32364d1a24ab9932e2f112ec9cc4ab2331a28cacb45e59464e51ecb10dec99c740f3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible35Modes.m830.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x2d5a4d79639534e68a4f59558d35745168185a36a33a68e986523094ed0b5012ee84d63135e44e40d39414e58539634e78a3a870eb8c4e1093c2a55d4558435650d595357551674a5a06968428ca1a32c68cb9a3aa18eb863c2a8f38a3cea94a10d7b64e0013d6d560025200988026adb2d004bb215992968028f28a520497250eb1c559c63caa ++
      wordBlock 18 38 0x3951558c38ce18b5ad35b44d6f139400e6ca3ac6ceb5c4f6893daa559d956f156101590357651695b8c91a32668ca023cad8f6aa528094bda6b4c9ad70b58135cc4e50d4f1a958535a50a3a2194b125c149aa70b428⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible35Modes.m830.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x78576b1aeaf2aae405b91213c2a55d4558135650d5953571515d5459d29681a6c1b9b8426ea85bba1741cdd84378675e9827a669ea5c7aa31eb8c7ae72b06ead306b4e9ad406bce2af3aad133b5306e11db9116e4cdb941538004f5b55800746d9ea49af492e0db55945664a7624de89aad1a6e0ddb9135b1ae6e209ba617a20ab441af48add14 ++
      wordBlock 18 22 0x76641b16e5a409b1ad7a102b500b7652e11b59829d0b378175e85aac4bab529b94353d224f5953d6c5a00d68187600dd890⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible35Modes.m830.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0xb912032e60cd9834c10d3a435a914dd059431654c599318e1065851963468c21a56869821a66a32268ca1a32c68ea863ae18f0aa3ce28f3aa528494bd25cd498a126a1cac1bad073b44ced4c1b7152e11db911453b68c80252009ab6ebd24b912433861630c65458f28a520497252e44d0ce98356914ed058d31953468da8f2aab441b43cedd14 ++
      wordBlock 18 26 0x9aa2e5d949a86e6b5cac0bad076b5102d500b8076e48d970526a9cac4bab529b9434530418c1068828ce9a3a61948c253b49ab2eb1aeaf2aae405⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible35Modes.m830.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x6ea85bba17610dd99378275e19d7a109e9827a669eb8c7ae72b06eac3bab4c1ad3a6b501af18abce2af3aabd2ab44ced501b7152dcd4b9336e505cc2bb3286ccd9b5133d4d135374d5d475771d84776284d8d13670ad9d29d1b67624ae0dbcc5b5d893ad1a6e44dccc99b1ae6e209ba617a209ea4cad106bd22b5106dd14d4c135691d8c13668a ++
      wordBlock 18 19 0x1d0b378176e05db9317312ed42cdd80376241e15d7ac72b1aeb9016e448cc81b3320d43cf56716c1b9b842⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible35Modes.m830.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0xd3a452f41530455411650c595318d10638419614658d1a308695a1a608699a8c89a32868ea863c2a8f38a3cea94a1252f498a126a1c9aa3330aeccc1b3366d44cf5173d4d135374d5c475751d8277611dd8d13670ad9d28356d14eda5200988026adb1630c65458f28a520497253316eccc9833a60d5a453b41634c654d1a36a3caad4c13668a ++
      wordBlock 18 12 0xd42cc68828ce9a3a61948c253b49ab2f3206d43cf56710cb9834c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible35Modes.m830.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x39a293d655634d5d145a06168daccc8350f3d59c4b4292d404b5a92ee84d50139414e58539634e78a3a870eb8c3ae7138424f0a93c62558c5575155dc558435654d5c5457551695acc2bb3286ccc1b3366d44cf5344d5c47609dd8474b40035000d7b6390013d6d5a003316d2ec84eb0c4f5a9664acc5bb332639014eb1c559c55803d8577668a ++
      wordBlock 18 20 0x3ac6d3c2d559d96840d4a0356d1d8a00ba21398293c6a57051660a5a16b32a6d42ccb4052d0a0d69135e58e54d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible35Modes.m830.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x5368a1a8886d321c288a9862cd18b596426090bce4b63930a24da22540095a8258d89ba4290b4a5ad298c4aa192ae84c500316a0c63231c48cb1b459d91840465611c2c4a10129584b0b5467251d29481b530aa1a1c870b21cac87352228088bc22a898b0b62cad9286ca79132e8d174e5358a1acc8b354979626c711818499c52d6592b2e4caa ++
      wordBlock 18 26 0x292054902849109a1e476b12635930aca50129415484284a1095ae29e54c68a32b2ccb6332e8916ce45d3117964745129104a5752d95518c14d63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible35Modes.m1220.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0xab346c4cbb3182ccaab36891636459d91958470b126314a10129584b0b52c65518c9467251d294c2a641d990ae661019880669919ba4682b5a1ad6a201aa896ae85c0ab706adc8807264a911ea51029500a71929cd4a83d6c11bb1322c500b3449174e520614d626a641c8827298dcba3a5322a441ab356ad154606126714b59591aea7452c0f3 ++
      wordBlock 18 37 0x1c91349e45c818a541116d649bc5281d4b585902eb00ad484252561c843a9116a501a9415174c470a11d14498c1295d4b655463053181999666d31a15d6a441a99572d8dcba2a447291aea522294cea81c6ac61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible35Modes.m1220.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 18 60 0xa44729488a533aa071ab186acd1b10a2c4cbb3182ccaab368813a4056a018d00664023a009524295810bc0454812348495b848da128084bda1a1c870b21cd488a0222f08a8662cad90a024a1b92a2e4c2aa41da9440a71929cd4a81d6a0f5b01cec11bb1102c4c8b344813a60532015480a6421a8c86b322cd5a9106ad15888c2423092b2ec0f3 ++
      wordBlock 18 36 0x1220ec0abb06ac13040910429911220a4d6286d724233a76b2a0f1b00cc12f404d98495a1264e128484a1aa501a941414ce0553015ae06658295d0a654436310e8a1a888a8622d658b6564a8a92d8e4da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible35Modes.m1220.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 18 60 0xc5d332230c9b4740aad08c34363642b99840666419ba4681d5a1ad6a101a8806aa25aba1701cdc0ab706adc84072a2e911ea51029500a71929cd4a81d6a0f5ab196c11bb1322c500b334b115ec4c031716c84772280c8c032360c9d27411bd1c499a8c6a641c88272e8e94c8a9106acd5ab456cc62c4c13168ec5d3b2711d0d81aa61a7453468a ++
      wordBlock 18 22 0x6ad269da4d1b49ab59700aec033b36ab26f1d1bc9c843a94171286666599b4c681c5a99572e8a911ca533aacd1b10a2c4cb⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible35Modes.m1220.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨8,
      wordBlock 18 60 0x8b656426090bce4a8a930a24da2c44731714c5d332230c8d972671c9b4740aad03cf4260d0d8c15a806560199008bc0254910bc04548116a048d21256c4992848da12f6868721cac8735222f08a8662a898b0b62cad90a024a1b92a2e4c2ac447b1300c82b72300d0a03471204e9814c80a64043601234e1accc4c13168ec5d3a2230c8577468a ++
      wordBlock 18 33 0x34073091064d62064621a1e876524233c80d7403304bd024cd096a4495a1264e123484a121286c4a1312860533815ae0a344295d0a65442f310e8844cb868621a888a8622a618b3462d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible35Modes.m1220.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨10,
      wordBlock 18 60 0xc9c4340aad03cf4260d0d8c95a8258d89a1c290b4a6312a864ab192ae84c500316a0ca1b32c6d1676461011958470b11c644759126314a1012c2d4b1954632519c9474a5206d48405256d4c2ac42bb111ec457b1280c5c5b20adc84772300d02af474a290a0a71129e44cba345d394d62c4c13168e25e589b1c4606126714a0612d65c8577468a ++
      wordBlock 18 24 0xd0d88c4a851b2b26f1521094843c4a109488256b8a7952a860c63031a28cacb32e8916ce45e5926d14a5752d95531814da2c5d332671⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible35Modes.m1220.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span830 : BetaIrreducible35Modes.m830.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span1220 : BetaIrreducible35Modes.m1220.Ranked models[3]! BetaPrefixes.p33 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input13 (by decide +kernel) h13))))


end Seven.GateBits.BetaIrreducible35Rows2
