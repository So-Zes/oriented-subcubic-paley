module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible14Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible14Rows3

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0x909d24daca42a294a9ab46815ac056b418d60656c199208bd823a408e94295b10bc842f61152c45ad8686e1a1e872a21cad888da423392a224ac992b2a4c2b930b64cada446e9cd2a83c6a11bab192c076b03cac4c9093c825a21253049ac84aa612d1a93c818d1065661ca992a369cd1a846aac66b01d0195c0665022f108d861cd6a4462a070 ++
      wordBlock 18 36 0x93d8191b86d6e22748ae92902db06b6cdad8abcac1ac089c042701122212a886d721d94889822b6192d2e90d6a76529daca8076ada5b00aec033066542363b133815590a468427410eb21b598ae962da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible14Modes.m924.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0xb00cf102ec4aa31310c4c6316d6c80d726f1d052f42a8d1bc9995c66d65a91a6a87694a9a70baad1aab68acdacc5aa726f2d09d3463366649a0766a981aba4701d9c1aa72a26911ba734a9d10a83c6a0f6ab182ac64b03cac4c9c42b7115cc856740add1a21c9aca93caa51ac4aa713596ae89c074a7347474c66651aba5a735ac4cac8d87474b ++
      wordBlock 18 32 0x66079995b66d6e95adb10aec5adb30aecc2db32b6cdadc88d722f6c98d72636c99db4233d09db42f666566c5acc8bc9902e68695a870700cdc870722a1cb4ba435aa035a9462ada5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible14Modes.m924.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0xd09d34633056b418d60656c22f608e94295b10bd845491152c45ad8686e1a1e8734a22368a86e4233908da42f292a224a8992b2a4c2b932b710adc446f115cc5c431712c846f2159c8d9340add1a234689d1d2412d104d64494c126b212a9056a818d106564295c10bc445ac868761ca98734642f1c42a71713c846b474c1132a1cd68a87710a8 ++
      wordBlock 18 30 0xc9bdb414c064402918109c048f284aa21dac889822da5c407b102ec4c4316d6c80d72761d0aa019951133b236305564291a109d043ac86b462da2936b316a9c81c326f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible14Modes.m924.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0xc8bc726f2d01c34274250b4942e256b095ad25c4097942686c9a1e26c609b1b298d8aa1b2ae90c42b310b4c5ad318d9181e4656d26704a075295b4b1812c644b5854c2dc42b7111bc45731712c846f2159c856f2364d02b7468929468a5a2521d1494cc4aa7135925c4ca6332ac68aba2465652633519d14c2ec42a71713c8468aba5318cf10a8 ++
      wordBlock 18 32 0x250791dadd0bd91d5929074a51831220c4a845b594870536ab1310c5b5b2270d052f42a84b58f111ac857094a925b449b5929e88c4ca32d3116d1466511cd649bc92da2536b316a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible14Modes.m924.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x35214e4ca39b39382b4e40d59945765633618ed8e621e98918b42e2d400d503358d8d71235e50e5004e10138464f0b53d61558d9567456101674959d3168408ca023ca9948ce523694a025cd298a166a1b9ab24da3536e55362b4dd8d6c1e968d66c1e2d0acbba5358d4ea1e4e111674b5a07a3c2b9735a62812d408b5aa4f0b9695c94a066a1d ++
      wordBlock 18 29 0xe48039221590056442326098900eb4c4e40956d15644d66ca8c99a3da28f6aa5ad19765262449ad726c1d9b2366cca35c40eb184f18156708f2a26a882ed8cd435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible14Modes.m924.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0xad6aad485b765538404f0b53d614f5915674559d9674959d31681b5a101b0a96e119b8816e999bba26ee91d07676205d9927a101ea89ad102b500af192d074b43c6d440b5112d500b540edcd1b744ae11bb9111362b4dd8d6c1e5b119da8576e56ec464e111563559d2db0a86ee95d9957a11ab503b8462e446b93393c2e558cd684476652e4ca ++
      wordBlock 18 25 0x15794b51d166ca5a4696d4c5b571da447ad72b4a9bb112ed1a559c1ba60b7441382b4e40d57135765566466c0add03574655e01e7a876b02b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible14Modes.m924.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x976566246ac0aed035b7656e01eb833833a20ce9035ad14bd8599219530695b8ca023ca98f2b6523394a025cd19734a628098a166a1b9aa26b440ad402bc64b41d2d0f1b43dad444b744ee11ab846ee440b93265a859b07a6ccebb33833631665464ce8f0ae52859735a62819a87a6acead40ed070b540833610d6a852f11665252819a876e4ca ++
      wordBlock 18 29 0x233a2af6b439ac8ea16b0a80e6a8548196b465af1976526b5cac19ab4a9af68abdaab9236ec44bb32aed02bb46835ac8f2a2bc600e40c54851891868448ed8e5c85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible14Modes.m924.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0xb7656e01ecc58f5035d4bc75633d807b66ce6c2a5b1aa6c6b5b8466e205ba646ee89d07676101d88176649e8407aa26bc64b41d2d0f1b5102dcd1b744add13b846ae11bb9112e4c9b940330adccc033302d4a035300d5c4b6280d8a176689d9d31da85bb33b3703cdd8dbba5741c1d995ad40ed502b735ae4cecc2a33363d9d2dd994b932b3361 ++
      wordBlock 18 15 0x1da81af6aaec44bb40b56f1d9c09ea886ed8dd03578079e95c7a876b5aaaf0bad035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible14Modes.m924.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0x1611062461940868448ed8e3c6697216621ecc58f5035d58cf601ed891833a20ce9035ad14bd858d11634864c919524654c8ca023c2d8f2a6523394a025cd19734a62859a86e6acacc2a730adccd935280d5c4b611ad846f615cd8c0b668dd9d27674c968d65a859b07a6ccecdd8c33631665464ce8f0ae5cd69a87b30a8d4a176118d8a043361 ++
      wordBlock 18 22 0xe11367030e40854f11640e3da296a065ad196bc65d94cc0bb36a9cdd8750330d6b052f29aa235710d9a2035020e40c5485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible14Modes.m924.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 18 60 0x566515d9559b3b3163d40d752f1d9b38b42e2d400b5ad2ee88bba435400d503358d8d79239400ea1b3ac6d38404e1193d614f5915674559d9584059d25681d5a56f3300ccc0b5300d4c0f5712d846b615cd8a036285d8c0b66892d8acda3536e5537635b0796c46cdc0f37632d0acea1e4e1113d63558d56846cc2a35285d8460b5025a1133361 ++
      wordBlock 18 21 0xd48136e50eb4c4f6a966ca5b0773266cdaa75033d49d3635c3ac615670d5c4366882ec0cd48539328e6ce3aa35382b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible14Modes.m924.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 18 60 0x26c60a43529460a5a52ac60c42b31ea8ca33458b9181e4757126354b5854670520ad48705252e121e848ba12a88687a1ca8888d6423390bca4aca930ac95922586ccbad45d6d28644b0da1aad8b3da42c9928b49594268b8a61d498752961530ce42ca930cc9510258789bac2a874aba5318cd1c2e49d65286051d2e1c2e8735a2a1d90a224cf2 ++
      wordBlock 18 17 0x95134a696434b498da1b5c930b4959525c68a61e3132929634b1d14c35868ae42ce92aa49794⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible14Modes.m870.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨1,
      wordBlock 18 60 0x72aa6ac66ab1d2c5aa458b9181e498d5267049d85281d4b0752d61519c1482b520cd494b530ad91ac68695aa60721c1c888726a9ca88a54629d10a83c6a4f1a9462c4704586d275b4a1912c76531d99bad6a191cbadab1dacc7645d71261d530cd4c70666b19aa872eaa9110a5359161e470b927594a181474b666519bac681c1aba5a4462c4ca ++
      wordBlock 18 28 0xa91d947aa6607a9d13b10ada866a544d901e640b9999268075a918700cdc1ad72a26902ea446e9d12a81daada5b00aec033b1325ca7049879aa1d728adca8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible14Modes.m870.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨3,
      wordBlock 18 60 0x969429591232848f21252c49aa8487a122e84aa212d68687a423390bca4a3392a224aca930ae4ca89332a90d6a7442a460a91c2a518ab182c0f210b261aad8b3da4289928b64aad933da9512ab1dacc76053581594066b029610a69442ca10d2c44f2868ba1aa892aa2a060ab1c2acf1b13c8195c0665022f11132a1cd68a8769118a5442c4ca ++
      wordBlock 18 35 0x291aca81d2a1a5a544c195b109c21cad88bda901ea446e9daca8076a0f6a846ec02bb132428f10565428600a58c42ce86eb22ba592aa6ac66ab1d2c0a804d70139404eb015ac0635823a5093c42559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible14Modes.m870.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span924 : BetaIrreducible14Modes.m924.Ranked models[3]! BetaPrefixes.p33 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))

theorem span870 : BetaIrreducible14Modes.m870.Ranked models[3]! BetaPrefixes.p33 0 3 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12)))


end Seven.GateBits.BetaIrreducible14Rows3
