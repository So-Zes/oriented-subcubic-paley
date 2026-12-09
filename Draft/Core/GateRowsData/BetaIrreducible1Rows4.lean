module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows4

def input0 : Chunk := ⟨10,
      wordBlock 18 60 0x4a4694a2b536b314a9c54431b59d09d0942d25e489b9429074a43529460a5a5298d8aa1b2ac6caba4318d9162e4606d195b470b51d5c499d9281b4a56d2d64518d9467651d25494bc42b7111bc456f1310c4c63211bc9d8740add0aa34689253449aa94b3c9434cc6aa4971a29e89261ec5aa4961e4a1812c35c9d64cbac45d654c74c9c6b434c ++
      wordBlock 18 46 0x31a24ca8944879199248999227648d9147aa526ab2076c89db2676d00d74036d01db4489d123744add15274676330d527a227650c02b336a919104ad852da5500ad427051b2b16d6c80d72b61d1bcb4b4bd023496d129bc8a91a2b0d4ada232d30cdac46d6526f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m3132.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨14,
      wordBlock 18 60 0x2c0acb9a22eaa4d4d137654e01e39b393b6357655601e58d31671a953465c749807a608599b38b5002d6b4b7022de88b7aa2ee90d792368ccdb0336e50e5003ac6d362e4d91936664dd853c2d559d95833561016c1d5b5323cad94a0252f6968ce5a8196b465cd29b0766c859b329604659d665c85973c8ba2b35654e61e4e58d5c358e8ae62ce ++
      wordBlock 18 41 0xd8803a201330054c0163008d102544099100d99236a04e81b3aa2533644dc095236564496d028d0b63c649691264c99b1126d5c5887a54352d2a4d48139214e48d4e40959035644d6b4c8c91a32668f68a56d198910b5a55a52e52d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m3132.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨15,
      wordBlock 18 60 0x740d5e01e7891ab02bb40d6d485b9b39362e4d91937614e1013c644f591583356101681b5b0756c445b531b1ad6e101b8806ee91d84076649da7476a05db9478235e8407a911ea89ac19ab500af192bd02b43dadd12b846ee440b9326ec44bb4693a2b6e58dd595b8b39382b6e181bbac74656d5106c119b9a2b440d3963570d5661eac40ee046 ++
      wordBlock 18 32 0x56b46b6a9b9a25d470568cd5a445a911b5ad79102b702b49dad676b5c4956d159b29d9137ad31eb5cac99ab4a9b640ee485b9236e91a55919d870ad182d470b94615d9558d31bb63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m3132.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨17,
      wordBlock 18 60 0x8c0ae3b63952165d9598216634c99b3ab02bb40d6e246b9b3ae71a0cd9033a40d58435ad0e6a852f614e5054f116648635c19324695b8c8ba32808f0b63cad948da5280968ce5a8196b465cd29aa266c859b32ab440af192d113b5102dc44b744ae11bb9102ec44bb32a50859987adc35973ca6288b5442dcf20e68ab0461565462ce98b3ae046 ++
      wordBlock 18 44 0x16c4c6b1bba06c3b031946035001ab2630ad8cd92d840ba32aec1dbb2343bac8c216b8601491056d11640c59131a40a34a9940ce56f1992166b5caf68abdaab49d2e01db9b2858f28caa26a81af112d0d6b51c2e5180e40c3b63152145d951891866ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m3132.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨21,
      wordBlock 18 60 0xceaa73b63d40d762466c199b0ad6c6b5b8406e6a9bba4741d9d84076201d992769d1da8176e51ea447aa26b500af192bd02b5102d500b734ae11bb9402ec44bb46b30adcca033300ccd9336a9cdc0b3761d4a035681d5c4b611bd8a03635cd9d25b963b5656e2ced8b39b8607411ad510b833b3085d8a21b9a2b5347634c7811ab103b811b5085 ++
      wordBlock 18 48 0x7b572b7aad6bc750d66f6b5e95b7b112b5adadc0ad6f6d4bdb5a81dad6dbda26f6a9d91379235eb5cac99abdaab5b46d6f1b644ee48dcc99b56f1d644f648ddad336b5c761c2e518ccaa363186c0add03575215dc7477655e01eac0aeb903b40d6e01eb891ae6ceb9c6b302b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m3132.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨22,
      wordBlock 18 60 0x8c0ae3b639521654d19807a6085d40d75485d807b62460cd9033a40d58439aa14bd858d218d7064c98c8ba32808f2b65236968ce5a8196b465af19a86e6a899ab266c1d9b2166c8dcca033300ccd933681cdaa73702cdd875280d4c035712d846e50859987b3963d987a6288cc58f6103153463aa9d440f634cd9c6839631565462ce8e8ae5c35 ++
      wordBlock 18 35 0x6d1a18c6065180d400530015400650094e53362ed48db5636d64405cf20f6883daa15b445d94189106b4c1ad72503395bc66b5cce40b5903da46835a58caa332a8d5c0839030ed8c54851891866ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m3132.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 18 60 0x57655624658d333aa9d40d75485d807b6246d9b38b5002d6b4b62e2dc08b7a22ee90d636368ccdb943a86ceb1b4d99937614e1013c2d4f1913d64558d95676560cd58405711167495a101695b5b5333300cda0736a9d5a075712d8237611bd8a0366892c40cdc354e8af3963d8b38bb032eeb0d4354e0ad6646d8a20e71ad440f60853987b3103 ++
      wordBlock 18 41 0xec852da04da813aa24ec1d4e6a957925664b3666d41db56765411b55102f688bdaa37650eb4c4c91952445807562445a4696b4ccc0bb34a9d52076485d92376b5c3946158705a52f32a82e688baa935344dd9538078e6ce4e6895035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m3132.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x2a468ada246181427452d3214a985b4495ad258b8979226e50a43529460a5a5298d8ab1b316b4ca33458b9195b470b528704a56d2d64519d9482b521c1494b8487a122e84aa212d68b07642f692b24a9a250d3214d125654971a268aca7a24987929634b1d14d4c86b464c35254409bac49d65286090a224cf229c68cbac45d654c7486aa62cf2 ++
      wordBlock 18 54 0x3264913648932491134819a408d240ac99924807923648407624f1900ba4035912a644c929c08c59532e5117614658e22ce8b32895002644099182a460ada5300acc03331e491d64480d52260489c12749509c14b4b840ba14a885b5a201d8ab26402b9122244a893348aa33310d5182b4b571462e8887a4af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible1Modes.m2646.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x702369113a819ac4f146d65427452d3194a966181a085709d1c288a411a96d1aa46ac103b09d2c510458b91c2d49d85295b4b0752d64519d94749520cd48705252d91ad666499b946ae91c1ad721c1c88872a26911ba83daa11ba9182a470a93c6a51850d31261e4a58d4c3553532ad1a49d652c356a182ccf245d654c7466aa5cbaca5346acf2 ++
      wordBlock 18 54 0x64981a489a4992a6c9b1c49c19546d85a288440ad121e461c1201e4ad6d92a864e5193ac68235a266689d9a5a571235c5ada4b5aa266b340917614658d1a2b65655c046a5c6aa103ab3291d644ad652b61521014b4b66e919dac6aa25ada57264a96d6a7192a4c9a9bc6c6f2b3449182b470752666666a9a066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible1Modes.m2646.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨3,
      wordBlock 18 60 0x6eb026f209d644b4c136b214a985b4626f2a411a96d1a9bcaa860b040ec274b1440139404eb0195b0664822f608e9024f10956425610a56c42f6116b448ca123ca121e848ba12a884b5a1a1b872b62a1b8abc62c1d90aa24a3392b26911ba83daa11ba91c2a518b03d84baca9c6a1a2b90b3a4c35ab46a9510b33c814d10a688434c86aa6cc74 ++
      wordBlock 18 51 0x176112e501ba4b1c4ac91090236a66606d8426caa6182102b8807a4035a646ec113b21c2c8ca0658c22ce1165622ce8987a2ccaa5c6aa103ab32aad0205b581dac0ad644b4b136aa16d6880762ac9900ae46ca91bca4cd2a64629c64aa462c500b344819aa08d729113a819ac4f105b441b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible1Modes.m2646.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨7,
      wordBlock 18 60 0xd1c4b4b4b666a9a066702369113a819ac4f1c444f235cd023594a966181a085709d1cdaca411aa91ab09d2c510c52a71b59c8a23291a646b5a0766ae91c1ad721c1c888722a2911ba744aa0f6a9182a470a9462c0f6c456f12a8c4c431318c856f40add1d25ca74ab46b16a966eb2ccf2c9d659aa96a689cbaca5346acf2b31d31759c9c6b434c ++
      wordBlock 18 60 0x69221a489a49829264d2443491270656a0cec458d9870676b5a27669695c48d712a5c5ada4b5a991ba899aa274a8bdac518b1b3ac6f6c644f191ac656f208dc8aa32681cad6f2b63d044f44add252d959572e52accab0b3b1761c9c0b296366e919dac689c1aa896b695c992736aa96d6a7192a4c9a9bc6c6f2b344b1364c6d732749cad674300 ++
      wordBlock 18 3 0x1c595a8b3b1963⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible1Modes.m2646.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span3132 : BetaIrreducible1Modes.m3132.Ranked models[3]! BetaPrefixes.p33 5 12 :=
  (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))))

theorem span2646 : BetaIrreducible1Modes.m2646.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))


end Seven.GateBits.BetaIrreducible1Rows4
