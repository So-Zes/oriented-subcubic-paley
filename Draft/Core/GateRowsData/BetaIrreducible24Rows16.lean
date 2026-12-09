module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows16

def input0 : Chunk := ⟨241,
      wordBlock 18 60 0xd20439920ed843ba114bc052f61532458d01664463a41953066ca19d2868421a4086b5c8c2ba32f68eb263b618ee863c628f34a528694bc2548195b465a1996a265acc973465d949807662859921666ca9ab2a6c2d9b2b66cd2ac0bab076ac2bab266ad11ab4c9ad402b842b41dad6d1b7346e01db9332e842bb18835a91933652f497352dcd4 ++
      wordBlock 18 55 0x5b1e1521855069856a6362b407ad8d60d41839060eb243da114918550015b585794163585acc16d705ba116e9065001ab286b4a1b6aa32858cd9236368dbc636f695b5a5b5996d7260ad98d926ac89b6aab0f5ae11abcd4af356d11eb491ad6d4b5c5ad840b6346e02db82b6e918bb0b6edaabb6b032660cbd833a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨242,
      wordBlock 18 60 0xba402e903ba416ec2abb0b6edaa0c99833060ce8835010d6b438420e3483b6114bd855011552458831634058d21640c64c8194146549196b468421a560695b8ca0234818d2a63b618f2a6523394a02548196a265a8b9734a601d98a0266ca9aa266a8b9ab2ab076ad102b4a9ad416b842af0aad033b41dad11bb5c46dcd2b8076e6caba10aec62 ++
      wordBlock 18 60 0xac0d6d81bb635833a50d41438460e4183ba214918550015d2458d616d6c5d9318e8867491a20c69051a46c6aca1b6b630a98c3da33608db5a36f68eb3a3da59406e524694bca548395b5a5b5b973425d9398a0e6ac8ac0aab6f6ae11ab901af0b6bc60af696d01bb447ad306b511ad6f2b5c5ad911b7342e01ab86b6e242b90b6e6d2ba06ae840 ++
      wordBlock 18 7 0x26159161185b1b943ca515b982ae615b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨243,
      wordBlock 18 60 0xe6483b610ee8452441540455491610c59031644c59911891063a419330654819b28674a1a56c6acc8c0ba32368c99a32808cd9a34818ed863ba18f2a63cd2948da52809520656d19686e5a1c96a2e628099b2a6a899aa2e6aca9b0b2b02eac1dab246ad11ab500ad6a6d074b446ed443b5326d913b7192dcd1b9112ec64973526accad406dcd4 ++
      wordBlock 18 60 0x9856e6cabb80aee0abb8c0c36f10e4003da1154005acc16d705ba41952c68431a40c69181ab286b4a1b6aa30a98cd9236368dbc63b668f5863da19520e5b5b96d72628398d926da49b6aab0a9ac6a6b6f1ae11ab8d2af686d01bb43cad446b5b52d8d1b7442e01bb910ee503b9b32e843ba34ae900bb0b2edaabb6b032460cd8033a20d4043549 ++
      wordBlock 18 4 0x16c6e30f19456e60ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨244,
      wordBlock 18 60 0x14a10554915bc458d11640c599018e9065051953065ad19b28674a1a40869921ad323b618ee863da294a0256d19686e5a8c96b265cd19734a5d9498a16648d99b2a6a1a9ab266aca9ad726c2a9b2b6b440ad116b4c9ae40abc2aaf192bc65b40ced0f1b446ed244b49d2d503b640edd12b8076e48dbb192ec651664e52849735262849aa32dcd4 ++
      wordBlock 18 56 0x16c6e30f19856833a50d11434850d41436f10f6843da515e505b5c16e8c5d931a2146aca1b6aa30ad8ca1633628dbc63c658f5863da1943c65b5996d725d93982b663649aa226d62ac1d6b6f1ae34abda1b406ed6d4b6346e02db940ee6ccba102e8d2ba40eec2abb0b6edac0ce8835490d6a035ad0e34839020ed843ba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨245,
      wordBlock 18 60 0xce8034810d40435a80e10838d20e4083b61149d0528414bc055011620c59131656c599017650624418e9064c8196b468421a40a32468c99a32f68d2063a898ed863c628f2a6528094bc25a8b9765262859aa266a8b9ab2a6cad9b34ab076ac3dab445ad2a6b842af192bc65b41d2d076b5112e6caba10aec64bb196ecd294a126a8caf18ae445 ++
      wordBlock 18 50 0x16c6e515bae35ad8d60e1183906154005794163585ba41891465001a4006aca1ad2c6ba41b6b630a98c2b632858cd8236f68f1963da59491a52f29520e56d696d6e62839b1926da5adbdab840ae34abda5b447ad246b5b5ad6f2b5c5ad8d0b7342e503b9b4ae840ba116e903bb2b43266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨246,
      wordBlock 18 60 0xee843da214bd853a41540457911620c58d11634859031656c59921952069581a56c6b4c8c2ba32808cbda3b618ee863cd2948da528094a0e528694bda548195b465a1996a265d9498076628098a166a899aa2e6aca9b0b66cadac0bab0aeac3dab429ad2a6d0f1b43d2d11bb540ed6d1b5c46dcd1b8076e6cabb35064cd94bd25cd4b7352e4cd ++
      wordBlock 18 59 0x2b885ba0645b1b8cbd6515b9687ab886b407ad8d60f68458d6164405acc16d705ba116e9065001a40c69181ab286b4b8c3da32858cd9236368dbda3ba48f5863da195b5a5b5b96e92628398d926ba49b6926daaac3cab0f5ad216b8d2af352bcd5b4c0ed6d4b6346e02db82b6e503b9b32e8d2ba402ec2dbb2b432860cd8834810d4043992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨247,
      wordBlock 18 60 0xc99832f60ce9035490d6b438d20e4083b610ee8452f014bd8554915e4458d01634459031664464c8196b466ca1a10869028c99a3ac98ed863ba18f68a503394bc25a1b97346601d99b2a6a1b9ab266aca9ad726c2a9b0b6b076ad102b446ad326b5a9ae10abc2aaf68ad033b446ed6d1b8076e842bb18aecd21664e52f4973526accb7352e505 ++
      wordBlock 18 60 0x8eb22615a98d8ab0350d41836f60e11838d00e4183da51491858d616d705ba316e905d931890063a21ab286daa8c3da33628cd9236d68dbc63ace8f5863da5943c65b5996d725cd098d9263a49ab226d629b696b6f1ae11abc60af352bda5b406ed11eb491ad446b541ad716b6102dcd0b80b6e242b90b6e503ba06ae840ba40eec2abb0b43246 ++
      wordBlock 18 2 0x945645b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 91 98 :=
  (((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))))


end Seven.GateBits.BetaIrreducible24Rows16
