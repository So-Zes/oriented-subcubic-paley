module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible2Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible2Rows3

def input0 : Chunk := ⟨240,
      wordBlock 15 44 0xbb5982bb34366f5609cc6c6a6ce20560bcc2d5c283a9977335316a875ce0b9d98ad71ba670ecea2c2a58d4b99174c143d688f5446a999541ae305cd5ba21847b0ace285cd1ce92286cd0dea89174831906695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible2Modes.m373.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨241,
      wordBlock 15 41 0x39b27522eed1ccd3a5a7532ee31dcd54c5a98d543ae715ce9b9d9826704f6332c6e59ad73996751cee8c2a58d4b846710ce98a87ad11ea88d541ae68e286c60d8d8a86cd44eba4585a71906695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible2Modes.m373.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨242,
      wordBlock 15 49 0x5d2ac68540d718166c8cda19bc9c03384e7523437689154d9aa41836b1036696ce40e169c2f389e733344caa74d508c16b9c23399677260e4e215cc8ba60a0e543ca87ad11aa991718b0ad6286c6c59a3b38831b2712ae922a246320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible2Modes.m373.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨243,
      wordBlock 15 43 0xec6aec8ddacc5e8c5b282751b4a9b35482e6d6326c6d99da5c2838997332e969d4cbb9aa0bd53a6a84609ec6e99ccb3a8e7726358e981d313a8e7745718ae68e306ce98c6d1c48ba48749d748b0b66691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible2Modes.m373.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨244,
      wordBlock 15 45 0x3b91bb52e6cb04ae0dac40b8a571b6676c70b4e669d4cbb8c773344caa62d4ecaa117142e705ce2b9d373b305ae172c6e99ccb3b93072710ae989dd15072a1eb446ae88611ac50b9d318d93895a891748b1906691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible2Modes.m373.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨245,
      wordBlock 15 48 0xab68e942e72e29ec688e6a6a54d4f5ab5376b31ad384e7364ea46a02d4d9b8918a571b6672070a0e169c2f389e7332e669d4cd4e9c56b8ccb1b96374ce119c3b3b93846710ce645d3054ccb9a17443142e362cd1ce922e906320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible2Modes.m373.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨246,
      wordBlock 15 40 0xcd0b9c19dda552070a0e969dc63b9aa98d53a6a845cecc16b9ad73876732cee8c2a58d4b99174c0e989dd150f5a23d511aa835c62b9a3847b0ace68ece98e245d2450d9a891748b0b4e691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible2Modes.m373.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨247,
      wordBlock 15 47 0x18d0b358e754bb2376a6ed666f47090e6c9d253bb4b9b3825706d616aced2e141c2f389e7334ea65dc6505aa26573a705ae372ce659d458393846710ae989dd150f5a235718ae68e286c60d8d8b347674c6364e25686d6691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible2Modes.m373.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨248,
      wordBlock 15 45 0x62c6c68946b3057614c736546d2a906095c245881b193636c70a0e169ccd3a9e773343b289954e9aa11827b05ae172c6e8c1c9c42b99174c0ea3a87ad11ab8c5735708f615ac50d8c198d93a48a1b55122e91616c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible2Modes.m373.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨249,
      wordBlock 15 44 0x62d8eecb1036295c6d99da5d2d3a5e7532ea79dc63b9977355316a845c50b9c173a704f62b5c6e99ccb3a8e7726358e989dd150f4a23d5332e315d10c23d8a17143674c6368e93a86f5448ba41748b0b66691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible2Modes.m373.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨250,
      wordBlock 15 43 0x19c1b38b39b2a9bd8257102e36c60bcc6658cd385a733553a6a875ce0b9d9827b0b962b5c6e99c3b3a8b0726152c6a5c42d11aa23d511aa665506b8c5734308f6285cd1cc6c9c4ad448ba4185a71906695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible2Modes.m373.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨251,
      wordBlock 15 42 0x2ad4e76262d8e259cd954dec6d8c2658ccb85070b4e669d2f3b8ca98b53a6a8760b5c6e99c233996751cee4c2a58d63846a1eb447aa2354ceaa0d82a71436306c6c59a398da3a4ea1b385b31916695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible2Modes.m373.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨294,
      wordBlock 15 39 0xe16aa94dce2c1338ad33a8b0756156c6b1c22b883710ae655d4650f2a2355116a2354ceaa0d718b055e159c5078c1b1b1b1b4636ae255d263a4ea1b5437aa275d23c2d385af191e695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible2Modes.m373.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨295,
      wordBlock 15 40 0x750776b315666f2a24746d314ae36b60d8e979d51bb8cb8ab71b2e7062b5c6879c3b399675060e8c6b1c233990a23d5116a645cd0c157847b18363606368e241d2750dea89974830b5e323⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible2Modes.m373.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨297,
      wordBlock 15 43 0x176b337967607494eed2a6f609574b4ea65dc654c6aa1d71b2e716129c5419ccb3a830a9708ce641d315075a2335116a2354ceaa0d718ae88e0a9c23385671836360cd119c433a431b57120e93286f6691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible2Modes.m373.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨301,
      wordBlock 15 52 0x773173a33b838ab72b2ea2ddacbb63a8eb56b2e32dcc8bb2b76b31796302cd9d9c5b3b0384e7521548ee24629570b4e179c4cba99771154a6e2adc6cb9c18a8315a6332ce659d41c2338837320e981dd05445aa077443142e360cd10e246a266322⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible2Modes.m373.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨302,
      wordBlock 15 46 0x30973b59bb599a1735666f2ce0ceed2a6f3a5a7532ee32a63552bb8d9738b04ce129cd699c3b399675160eac2a5c41b99074c0ea21dd05075a23d5116a2354c8a99d541ae88e0a9c2338567388b1b57122e922a246695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible2Modes.m373.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨304,
      wordBlock 15 40 0x772146b304639b5c1bd8c9b1b5b85a753374af05ae132c5478ad31a1b0746358e115c42b990732ae981dd050f2a2355322a81e0acc2358a0f1b1b1b47122e93286d5448ba45748f0b5e323⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible2Modes.m373.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨308,
      wordBlock 15 41 0x66f5700ae6caa03636c6334ea8ddc654e9aa53738ae95e09ec2e99ad73a8b0ab6358e20dc42ba8ea1eb4466a675cd5c15384670ad6283c6078d8f34767116368e25686d5d23c2d785b3191e695⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible2Modes.m373.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨309,
      wordBlock 15 45 0x381e76c776b311ae2abc6b4e019c4b39b2a1b946d2a02e0decd2ce669d4f3aa377195316a765508c56b8dcb38467726156c6b1c4350f4b9ab7443055e285c6078d8b344668ece219d21c4850deba4185af191e690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible2Modes.m373.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨310,
      wordBlock 15 48 0x769152af0576310cc6b9a1b346e6cecdaac5a58d8ba907647501aa6f5523c1bd88171b6309e7532ea8ddccd4c5aa1154a6a95dcecc5418ad71ba66b5cea2c2a58d4b883732343d688cd4ccb9ab74430ace68e7121437b0b4e320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible2Modes.m373.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨311,
      wordBlock 15 48 0xa06b768aed660aecc6ac5a5c0339b277695016a0354d9c1bd9db184f389e7334ea65dc63b99a98b738ae94e099c16b84a71506372cd6b9c233a86751cee4ee8a87ad119a99d7346e88e0a9c50d8d8b3476710ce90e24286f6320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible2Modes.m373.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨312,
      wordBlock 15 45 0x39337352ed21db1dcabcde4c5adc0339b2a365536704ae0dac24785ab1036696ce40e665d51d4e9aa1154a6e715d2bc16b9c233a838857322ea2287950f5aa0773571436360cd119a3b3a431b2a1b585af1906690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible2Modes.m373.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨313,
      wordBlock 15 47 0x1823b155e2f4cd999d298b63bb2a3695366a91dcdac1bd8819d4cba9e7540ea8ddc63b9aa9d35422e715ce9b9d974a7095e2a3cea2c6b1c41b9917510ea3a87a5503b9a382af1436303c6c79c473a631b47121437b191e691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible2Modes.m373.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨314,
      wordBlock 15 46 0x1db15ca9ba079bd33a5316b700ae6ca8d95405b9b3836b091e16ac40b8a571b6676c7334ea65dc63b9aa9d95422e715ce9c2578a8315ae751cee4e20dc42bba2a1eb5332e68dd10ba2382af1b0674c6364e25686d5d20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible2Modes.m373.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨315,
      wordBlock 15 49 0x5d187286e2adcd4bb4876b2ed8ea14d4aba9eb546717ae35acd9d9bc9cd93a9076475016a91e205c40d8db334b6720713ce665ccd54c5a9d354a6a95dcecc5418ad71ba3991a999540ee6add10c50d8d8b3446710ce90e241c48e320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible2Modes.m373.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨316,
      wordBlock 15 48 0x7286ee29c8854abc22398d7342e686cd999bd33b1316977695016a0354d9a9bd5482a91dd21c1bd9db1d51bb8c77355422e715cecc133827b05ae751cee8c6a5cc8ba88774543d688cd503b9a382a70ace68e7121437b0b4e691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible2Modes.m373.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨317,
      wordBlock 15 50 0x1c443b62b853740ee8cddaccde8c5adc0339b2776946cae6ce095c1b5848f0b56206ce419db1c4f399a7532ee31dccdce2b9d374a705ae2a0c6e59c233a86751cee59dd1c42b886774543ca87adcd5ba238a1b344668ece22e2431906690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible2Modes.m373.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨318,
      wordBlock 15 47 0xed31db1dda2c11d83d307ae14cc5578bd18b63805736546d2a9060dac40d8dadcccb99a753cee3287654e9aa1154a6e7160b5c2578a8f1a1e374710aea21d4750f5aa0773570ad6286c606c6c98da3895a1b5748f0b5e323⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible2Modes.m373.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨319,
      wordBlock 15 45 0x3a8676b2ed6aed162abc5eb9b333a5316ca24746d2a02dc95b9b4ea65dc63b9aa98b53b2a845ce9ba53827b15062b5c6878dd33a8e7726358ea39dd150f4a9997346e6add10c50b8c0f1b031b4a1bd74830b5e691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible2Modes.m373.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span373 : AlphaIrreducible2Modes.m373.Ranked models[1]! AlphaPrefixes.p311 90 120 :=
  (((((ModeRow.Ranked.leaf (j:=90) (ids:=AlphaPrefixes.p311) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=91) (ids:=AlphaPrefixes.p311) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=92) (ids:=AlphaPrefixes.p311) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=93) (ids:=AlphaPrefixes.p311) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=94) (ids:=AlphaPrefixes.p311) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=95) (ids:=AlphaPrefixes.p311) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=96) (ids:=AlphaPrefixes.p311) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=97) (ids:=AlphaPrefixes.p311) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=98) (ids:=AlphaPrefixes.p311) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=AlphaPrefixes.p311) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=100) (ids:=AlphaPrefixes.p311) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=101) (ids:=AlphaPrefixes.p311) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=102) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=103) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=104) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=105) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=106) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=107) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=108) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=109) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=110) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=111) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=112) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=113) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=114) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=115) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=116) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=117) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=118) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=119) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible2Rows3
