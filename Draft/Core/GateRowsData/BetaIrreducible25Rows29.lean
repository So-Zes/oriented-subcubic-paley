module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows29

def input0 : Chunk := ⟨313,
      wordBlock 18 60 0x16644599218e9065481a528695b1ad306b5c8c0ba32368ca0234818ea063ca9940ce5233948da528094a0e52d49520656f19686e5a1c968ce5a8196b265acc96b525cd198a0266ca9a86e6a8b9ab2a6c2c9b32a6cd2cc59b3300ccd833362ccd933501cdc073711cdd873766d456f5303d640f615a0cd9835a914bd25cd49ab333366d5c47674a ++
      wordBlock 18 52 0x1557b555cda2ac595e18eaa5c1b9920e6cabd940f654b0dbc45b5b16d705b941952c69aa1ad2c6daa8c0da36368db4a36f18ebc63c8195bd25c8398a0f3500ce4075159d457b535cd540f574ed64035b13d82af614cd8c0f6500d95336748da40369030d68439aa0ee843da20f6a853a4153c4595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m2542.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨314,
      wordBlock 18 60 0x19524654c196b4694a1ad3232808eb263cad940ce523394a0256d19686e5a3396a125ac996b465ad4972125cd198a0262859921666ca9a86a6a1b9aa126aca9b0aa6c849b2366ccacc2b73362cdc4b3749cdd2b3761cdd8b3b61d444f511bd4a035303d640f608dd846f615ad8a036302d92376505d9a3452f41664c695a94a125cd498a13611d ++
      wordBlock 18 57 0x38f11557065ab8c0d63235980af3905dac0c33a50d3c436f10f6945b5c16e4c5b9416e905d931a6a86b4a1b69634858dbc63af18f216548095b5266d2cc5873305cd2033505cd587535cd52135503d5a13574cd62035b13d6d736159d8c0f631dda40c33a00d52435a10d6a035ad0e6483ba10f68854f11552459901664463a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m2542.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨315,
      wordBlock 18 60 0xd6a035ad0e3483b6114bc052f614e90554916348595b166405d9418e9065481952465ad19b2868ca1a560695b8d2063a818f2b63cd294bda548196a065a8397212628599b2a6a849aa2e6aca9b2b66ccacc2b73302ccd8336a9cdc5b3761ce40b3b61d444f5300d4c1b5716d5d275903d82b7611ad8c0b648dd9a336702d9d26528498a133306 ++
      wordBlock 18 46 0x1756c535b18d6c33a50dbd858d616d6c5b941952c6b491ad2c6b5b8c3da36818db5a36f68f2063c8594bca56d695bca5c8398a0e668c99b4b3161cca173485d445b514bd458f5313d52135503d5a135b13d6d6f60abd92336500da40f6b59dad6c32f60ce803549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m2542.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨316,
      wordBlock 18 60 0xe6483ba10f68852f615524595b16644599218d7063a419520654c1a560695b1ad7232808d2063a818eb263ca994a1a52d494bda56f1968665a8396b265acc98076628099b2a6a8b9ab2a6c1d9b2b730adccabb3360ccd8b3364cdaa736aecdc47374acdd875113d4a1b5300d54075903d82376285d921435a9193363286973526accd5c47674a ++
      wordBlock 18 42 0x8cbd6521e99a173885d521b65030dbd85b5c16e5069aa8c3da36f18dbda3a868ebc63c85943da56d69720e628399b4b3161cca173485cd4033886ced8b514bd4d735503d5a1b574cd6c4f5b5cd82af6303d9a1769030cbd833a20d52435a1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m2542.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨317,
      wordBlock 18 60 0xd9c1769030cbd833a20d52435a10d6b43ba10f68852f6153c4554915bc458d016644599218d7063a419320654c196b4694a1ad306b5c8cbda3ac98f34a523394b5252f095b465a1b96b265acc99b2a6a1a9b06a6c1d9b0aa6c2d9b32b3300ccd933749cdd873b61d444f5300d4c1b5716d640f6300d8c0b6505d9c0b674c1664e5cd4ccc1b674a ++
      wordBlock 18 50 0xe3c4555c196af3905d541b6b030ce9436f60f6945b5c16e4c5b941764c6b4a8c0aa30f68cb5a36d68dbc636f68eb3a3af195b5a602d9907666cc99b4a6ad4cc45b3161ccc173500cd4173549cd5873b62d445b535cd54035503d5c43574cd6d73614ad85336159d8c0f631dd9527654c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m2542.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨318,
      wordBlock 18 60 0xed843da214d9055491656c59921952065491953065ad1a5606b5c8c0ba322e8c8da32808d20634a98ea063c2d940ce523694a0252839686e5a1c968ce5a8996a2e62809a86a6a1b9aa266a8b9b06a6c1c9b0aa6c2c9b0b73166ccc0b3364cd2a73701cdc4b3766ce40b3b61d456f5303d5c075712d846b6302d8d936505d9d3369021664f3366 ++
      wordBlock 18 55 0x555ed5570555c1657a662a9b22f654bdac0833a516d305b5c16e4c5d931952c694b1a6a86b4b1b6886da58c0da36368da0636a98f206521c958ca568195a265c1c9720e602d98a0e641d99a273305cd4173901d457b535cd4d9b5503d5d33574ed5d875910d6c4f614bd8c0f631dd947767050cd8033a20d58435ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m2542.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨319,
      wordBlock 18 60 0xd6a039920ee843da21552456f115e44595b1664059921953065ad1a52869921ad3232368ca023ac98f2b63cd2940ce523694a0256d19686e5a1c968ce5ac996b325ad1972125cd198a02648599b2a6a1b9ab266aca9b2126c8d9b2b730adcc59b3362ccd933761cdd9b515bd856b6485d9237668d0d6a452f494a125cd498a133366d4a13674a ++
      wordBlock 18 40 0x1557a622b0e3c4555b1657a5c1bce21433a50dbc43da516d2c5b5b16e50654b1a6a86b4b1ad6c6da28c0da36368dbc63af199b4b3285cd2033485cd5873880d457b5484d5a13574ed852f6159d9a176885dad2c33a00d52435a1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m2542.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨320,
      wordBlock 18 60 0xd6a035ad0e6a853941532454f115b4458d11664059921765064c9196b632f68ea063ca9940ce528694bda548195b465a1b96a125a8c96b465c8497346628098a166a1a9a86e6a849b0aa6c859b2b26ccdcc2a732aeccc0b34a9cda073689cdabb511bd4a1b5689d640f608dd846b611bd8c0b648dd9a27668d1664c64cd98a133286d4a13611d ++
      wordBlock 18 56 0xe3c465ab1a6ae521e980ae662ad4c6f5486d940f6b02dac0c33a50d3c435a50dbc436f60eb243ba40f69456f6163585b9416e905d931a6a86ba48c3da36f18dbda3ace8ebc63c818f2163cd5948ca56d699b366a88ccc173480cd4173881d52135684d5a3b5b13d82b36303d92336688da2036903da46c32f60ce8034c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m2542.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨321,
      wordBlock 18 60 0x15bc458d116348595b19320654c19b2868ca1a3486b4c1ad7234818ea063ac98f0b23ca98f34a503394a1a56d19686e5a1c96b265ad1973465cd298076621c9921666ca9a8666a1b9ab2a6c1c9b2166cad9b32b30adcc59b3364cd2a73681cdd9b515bd4c035306d52075712d5c5b60add8a176302d92376689d9a376702da40833668ca1b30ae ++
      wordBlock 18 54 0x988ac38f11556c555c8cbd6548696b5a6685ce21755060d59836d10dbc43b6615bd85b4b16d305b5c1952c6b4b1ad6e30f68d21636d28dbc636f68ebc63c858f35650f6958d256d695bca5c1c9734266d2cca173500ce2073900ced935116d5d335b4bd6d335b63d852f6b4b0d32438d214bc052f614d9054c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m2542.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2542 : BetaIrreducible25Modes.m2542.Ranked models[3]! BetaPrefixes.p331 113 122 :=
  ((((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible25Rows29
