module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible2Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible2Rows2

def input0 : Chunk := ⟨146,
      wordBlock 15 52 0x2910b10d6d5cb4c98349db21484c039ad85420ac2960c373498313a8a7745286b055635ad505aa30a8254ccc159847328ca1615052c685c44d8c9b1a374498c933a281a5086b18d6b04234943530ae65497b24c98a00d402ad6b5ad908166484c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible2Modes.m373.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨147,
      wordBlock 15 49 0x4c1c843d09d2531ca8b96b335826ca95b5509cb1316b44290876b2a44a06152b2b0a6c2142f295052a2b0556a84a99954050aca1615032b5658c8b881b1937469d213a7281e5086b0b16b04234846b2a20a0197b24c9cb5b2102cc90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible2Modes.m373.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨148,
      wordBlock 15 46 0xa4415a34f2ab586531cc1a2c0d35a66b615832c1c6c20dcd260e4c2a9dd14a1a95052a2b1b25064a2395473088a8195ab2c685e54d0d1b1936346e8931a26354ce89d396164a88280c5ec8d91a64c4c9cb5a56b64c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible2Modes.m373.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨149,
      wordBlock 15 51 0x6e28b44424696992d6660d169037649db214843b29ad735b0b06170837349dd142f294652a0b0556362d518541308e65196322c685c40d8c9ba24c6499d140d281e5086a1194af2c2b58c6b58e1194a1a99526c89326264e500cb5ae1034c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible2Modes.m373.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨150,
      wordBlock 15 57 0x43542816b14ca4414a92b46a6556caada28467091a13a4a6396b32d7a60d4c2a9b2b3688a9015232ad2a5a65264a4e95212a46649cd6b2a10560cd07294352a0a54560aac6b94472a66551cc152a0656acd0f1b193746a069421ac2b5ac708d2141ca1e95106c81402c206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible2Modes.m373.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨151,
      wordBlock 15 49 0x2d595b2b091a13a4b4e98346ec93b627b285210ed65034a4e9ad335b0b06260c4ea2b0556112c6c5aa10a82151ca0e9533308a650142c2a0a58d0b889a1a36326c68dd1a6324c6899d13a62c2c5ac05ec8d91264c5ad308166484c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible2Modes.m373.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨152,
      wordBlock 15 53 0x42985296b14e112c374291054656882d9584e90d8260d4c889b2a5a453b4a7b55a470a42601cd6c28185038a8415292b0a5854b9aa7515286b055635ad509845308e651942c2a0a5c44bcaa81a5858b18d6b02d63846932aca0317b54c9ca00d6b5c205⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible2Modes.m373.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨153,
      wordBlock 15 59 0x5e2940b285653350ac0a1716882f446c0d48d424684e90aae1b043a29439298e5a74b5e96c655a4b4827694f6aa13a14843b2949854a4ac2960e2e105cc8d07275150bca5194a8422285405414b1a97112f2a6878dd1a6324c6a9d3940d281e52bd08ca11a4283280c6c8d3274206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible2Modes.m373.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨196,
      wordBlock 15 37 0x3a9ea9d371af1ba66b5ce6ac2a58d5b843732ae98dd473ba3a0e943d688d5446a99d5416e31dcd5c153846b0af6286c6078d8f34767156364e255d2750d9ba45748f0b5e691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible2Modes.m373.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨197,
      wordBlock 15 43 0x17396a7adc2cc634c1318b638067365448ee92e295c6d99a5b391399a74bcea7a895d4c5b8d9827b095e2b5c66b8d0f1ba673260e8e219d31ba8e77477356e8ae285c6078d8f3473a4ca1bd51330b5e16c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible2Modes.m373.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨199,
      wordBlock 15 42 0x1848b8967364eecaa036095c2dd881b326305e70bce669d4cbb9aa26b5316a6354e9b8d9826705ae332c68d9cd73ba30a9710cee8a87ad4ceaa0b7347054e15ecd1d9c55d2650d9a89d748b1916691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible2Modes.m373.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨203,
      wordBlock 15 49 0x395e7356ed8ea66d4f5ab57765717ae315c6bd9b39c03384e7364e92dd48d405a9b3548ee265d25c40b881b1b66696ce44e179c4cb99aa8d751b2a74d52bc56b8ccb1ba384374c6ee8ea21d505b9ab7457143668ece9ce246a266322⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible2Modes.m373.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨204,
      wordBlock 15 41 0x5d1ace0aeecaa6f5523c12b9db182f39837532ee6a89ad46baa5771b2e74e09ec16b9ad739967747086e98ddd1d0f5a887533aa82dcd1c153857b3476715ce98e245d2650d9a1bd513ae916691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible2Modes.m373.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨206,
      wordBlock 15 40 0xbb5785330916206c6d8e669d2f3a9ea26b53a6a95dc6bc13d82d70ba634660e8c6adc21b885732ae98dd473ba3a0e943d688d5443aa07718ee6add15c50d8d8dc48ba4c749d437ae91616c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible2Modes.m373.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨210,
      wordBlock 15 37 0x39b5a9bd880f1933b8ca26571af05ae2b4c68d8dd335ab0756358e10dc22b99574c6ea32879511aa88b533aa835c62c1598d8d8da31b5712ae931d2750daa1bd748b0b5e695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible2Modes.m373.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨211,
      wordBlock 15 39 0x18ab3379316b700d8a571b63a5e77195422e365ce0c2e98a8315ae343c6e99cc983a30ac6358e119cc83a8ca23d5116a645cd0ba219a23388674e6368e241d263a4ea1bd5132e906322⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible2Modes.m373.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨212,
      wordBlock 15 43 0xed8ea8f55acbb598ab338b38037497500ea6f60dec2dd8a431b6546ca98d543ae2adc6cb9c18a8315a62b5c6e99ad583ab8437320e98dd443ba0a23d5322a835cd0ba21857b142e74e636ae9231906695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible2Modes.m373.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨213,
      wordBlock 15 43 0x1547aed66302cd0b9ab1c033a4a7769501aa26d4dec12b837b390676c70b4e179dc654c6aa1d71b305ae2a0c6659dd1c23399074c4ea3283ad11ea88b533ae31611ec2bd9c433a631b57120e93286f6690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible2Modes.m373.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨214,
      wordBlock 15 43 0x1765736866f262d6e01a8dad403a897548304ae0dac40ce615dc45508b8d7738b05ae346ce64c1c9c22b8857320e655d303a88a0e543ca88d6710ce9cc6d5c4838957491436aa245d22c2d78c831916690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible2Modes.m373.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨215,
      wordBlock 15 41 0x66f27006ea428da5403a8975482e6d6203c40d8c9b1b6669460d6c2d1d2d3b8877195422e365ce2c6e99cc98d638437320e98dd443ba0a23d718b056615ecd199d318da38907499437ae91616b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible2Modes.m373.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨216,
      wordBlock 15 42 0x2ed666accde4c5adc01b9b5c5218db33b63855730aee3282d5c6bb8d9738b1506374ce64c1c9c21b885732ae98a879511aa88b5322e685d10c2358a17346674c636ae93286d5448a89974830b5e320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible2Modes.m373.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨217,
      wordBlock 15 55 0xe1adc0f387272bced8ea3ad5acbb2b76b315662f2c6058d7b1b366c8cde59c59c01b8067496ea42a01dc4cb92b881b14ae36cce44e169c2f3aa0a8d971b315062b4c56b8ccb1a363747086e641d303a637510ee82a645d10c50b9a23388674e7120e922e906320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible2Modes.m373.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨218,
      wordBlock 15 46 0x2ed66685cd599bcb38338037521500ea0354deaa417132e6d6095c1bd85bb3b63a5a7540ee21dc6546ba98d543ae7160b5ce659dd1c21b99074c6ea21dd05075a23d541ae31615ecd199d333a731b57490e93286f6695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible2Modes.m373.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨219,
      wordBlock 15 47 0x17116ed66302cc699ab3368316b7006e6d689151b5c12b836b103676c70bce615dc65132b8ab71aee3660b5c5418d1b35a677460eae115c42b990751941ca879511ab8c7846b388674cce9cc6d5c4838957499436ae916690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible2Modes.m373.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨220,
      wordBlock 15 42 0x28d6614c736b500ea25e206c64d8db1dc43b8ca26571af05ae132c2e98ad31a1e37460eac6b1c21b845710ae641d443ba0a1e5447aa645c63c159846b1b1b1b47120e255d2650daa1bd5122e91616b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible2Modes.m373.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨221,
      wordBlock 15 47 0x173a2e755d28ba54e919d3950cebb598ab1827316bc40d8a4314ae36bcd299c8983630b474bcee32e7162a0c6878dd339930746158c6b1d313a8ca88b5322e685d10c2bd8a171b1e68cce98c6d1d263a4ea1bd74830b5e320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible2Modes.m373.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨222,
      wordBlock 15 43 0x176b307962ac609cc5adc01b9b5a9bd836b148636c60bce155c2d3985aa1d71aee365ce2c2658a8315a6374ce1cc1d5c21b995a1e5446ae315cd0ba21846b0af6285ce9cc6d686f544cba4185af1906695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible2Modes.m373.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨223,
      wordBlock 15 40 0xa359547b15666f262d75136a6f6095c6d78db3391385aa98d543b1996343c68d8dd183a30ac6358e119cc83a637519447aa22d4ceaa0d857b18367106368c6d5c483a4ea1bd85af1906690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible2Modes.m373.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨238,
      wordBlock 15 41 0x6206c64d8db18ccb19a70b4e669d2f3b8ca98b53a6e71609ec26585d31ba66b5cea2c1c9854b1a9710b41ca88d511ea88d533aa835c62b9ab82a70ace306cd1cc6c9c4aba4ea1b5513ae916695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible2Modes.m373.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨239,
      wordBlock 15 45 0x62aebb58e259cd95405c52b8db3324669670a0e169c2f399a74bcea79dc654c5a9d9738304f62b5c6658dcb1ba6708cee4c6b1c233a8ea1e9447aa665c60b9a1744308f6285c60d9a398da3a4ea1bd5122e90616c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible2Modes.m373.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span373 : AlphaIrreducible2Modes.m373.Ranked models[1]! AlphaPrefixes.p311 60 90 :=
  (((((ModeRow.Ranked.leaf (j:=60) (ids:=AlphaPrefixes.p311) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=61) (ids:=AlphaPrefixes.p311) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=62) (ids:=AlphaPrefixes.p311) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=63) (ids:=AlphaPrefixes.p311) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=64) (ids:=AlphaPrefixes.p311) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=65) (ids:=AlphaPrefixes.p311) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=66) (ids:=AlphaPrefixes.p311) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=67) (ids:=AlphaPrefixes.p311) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=68) (ids:=AlphaPrefixes.p311) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=69) (ids:=AlphaPrefixes.p311) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=70) (ids:=AlphaPrefixes.p311) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=71) (ids:=AlphaPrefixes.p311) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=72) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=73) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=74) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=75) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=76) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=77) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=78) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=79) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=80) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=81) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=82) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=83) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=84) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=85) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=86) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=87) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=88) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=89) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible2Rows2
