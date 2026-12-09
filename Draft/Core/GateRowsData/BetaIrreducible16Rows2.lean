module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible16Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible16Rows2

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0x111204569872564a8da837aac660635823a50a56442f21152e22a088ac22aa18b096423390bca4a0b92b2a4c2b932a2905ea41ba9468a71b2ac60b03cac133b34a8156c06378195406670237108ed428d9115ac458a86b7a1c9088a8622b18a8962a9d8aa969058a44a29c56a73baa058a84c2c50a0657022f1116aa1c2e8735a2a1da437ac448 ++
      wordBlock 18 34 0xa72564d6b06440195b089c02918876521dac8898222f6908da42f692d2e4cad936aa94a8a80d6a0f6ab192c02bb00cec4a8053b8299d10dce1a9888ad6905cb142ec52b0624018da08c8023b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible16Modes.m834.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0xc45af1713c8bc74633641b99858669719b9c682d5a19d6a161a8986a981aa996aa86905ea43ba9528a71529c6ca7442c133b1422cceac4573209dc8a8322b0c8cc326b1c9dc7412bd05cf42b0d0cc34688d1c2b4732641a1985466171aaa56ae75c068702c29058a715ac130b14ab1128c5a4322b1d1c2d98906ae9690dea735ac448c8c83474b ++
      wordBlock 18 32 0x6a06e942dd08d9a959a56b342f266649aba472d2e9cd2ab696c4c9c8d9340add1bcb474966159985e72e2aace1b142ec52bc5d5322a5c8ad5aa1d72a369c2ea837aac66b16ab10de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible16Modes.m834.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0xd18cc15ac0635823a510bc8454b8687a223588ac22ae18b0962ca5908ce42b090bca4a0b92a224c2b932a24ceac82d722a0c9ac72771d04af4133d05cf4330d1a23470ad1cc8156c06378195406670237108ed428d9115ae1ade8705a1c90873ba22a18aa771098c44a31690c84c32371d1c2f47730657044ca116aa1cd68a8762ad9c8c83416b ++
      wordBlock 18 26 0xc8dd24d6b0644019180a4621dac932b7201dc89c32364d02b74749053b8299d8aa801890063682320111204569872562ba592a3710dec45af1713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible16Modes.m834.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0x250b895ac25858971025e509a1e298d4c42b31420c5283282ccb0b45959181e461411858499c1281d4a16129594b1814c2bc5c4320b5c8a8322b0c9ac7412bd04cf42b0d0cc3468829ed4aa252ac80ab9d314a8c58a3182cc73346151185c465511c16471b9464851dcf1098c44a3116cc8a872371d1c2f47332a874c7b2470b91d6cc8c83416b ++
      wordBlock 18 19 0x3468d2aa9528d9535a74068250b5191049bc71712c8d9346f2d1d2722a5c8ad4aad94b19947b2c437b1713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible16Modes.m834.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x39034e58539634e70a39e28eb1a3ae30eb9c4e1193d6155d4557715604d59435654d5c5457551674c5a07632c68cb9a3aa18eb863ca98f38a52339734662859ab28b52a2d608d4033584cd73335ed0e58239628ea0d3ae34eb9d4f1b93d6955d4d577356151594459931685c5a51232a18cb063ce68f3ba52b194b066a9d3901558038c81a6a8d ++
      wordBlock 18 32 0x35bc53c2d5a101691a8f2b65236949d252f69734a6a1b9ad70e584565065c1398b08b4052d5a4bba535a44d7b24f4893d6c59d2d68035a36a520694ed25cd69a9326ad92d0b8bba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible16Modes.m834.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x741c1d80376241ea1db41c2e1184e1193d61559d1575155dc558135650d5d545a075b1aa6e205ba666ea85bba278275e19d7a215ea5c7ae72b06eac3bab446ad306b4e9b41d2d0f1b44ced444b540edcd1b744ee11ab91113c264f1b93d695584d5854565115954599316805746d1d8917ae36b4c2b9132e50a4f0b9580376651ea8daf48ae502 ++
      wordBlock 18 25 0x2d44657159b16955bc567495a409b840741d9e840ad2a6d0f6b846ee4c9b9401660d742c5e19a7ae6ab0e9b81713d2259d2d68035a369b0a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible16Modes.m834.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x1650c595318e1065851963468c21a608699a8c89a32e68ea863ca9948ce5cd1ac1bab0eead11ab4e9af38abceab41d2d0f1b44ced503b7152dcd1b744ee11a0cb8434c20d3a852c114dc459441655059841930865821a67232a18cb0632e18f39a52039a8366a9d9ab6ab4c2ad3aabce6af3bae44c0d5a453b41a368695c8c81a52819aa36bd22 ++
      wordBlock 18 26 0x9aa6459138f2b66280af192d033b5102e4401a614699db8172520694ed26a4cb41c2dcd6b9016e4480cb1833a20d50438c20e60853741530458d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible16Modes.m834.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0x6c6a9b8466e999baa16ee89d07476205e19d7a215e9827a669ea5c7ae72b0eead11ab4c1ad3a6bce2af3aabd2ab43c6d133b5112d503b7152dd13b846b30a9d4c0f5374d5ac75751d5dc7609dd846b615cd8a17668dd9c2b674c76151d89176611e85c7a611e99c7aa75eb8dad30abc6eaf39ae44cccc8b52b1d4d075733b932ae502cca073361 ++
      wordBlock 18 15 0x2bce1d5d51bba57600dea1daf0badcd6b901730a8cc81b3320d58cf6118d9d2db06e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible16Modes.m834.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0x1530455411650c595319614658d1a308699a8ea863ae18f2a63ce28f3aa523398a166acacc2a75133d45cf5303d4d135771d8277611ad8c0b6344d9a37670ad9d3032e10d30834ea0d60853711651059541930865821962869841a67232c18f09a3ce68f3ba52b19aa773169ccc8b3341d5d4c35691665068da1a57232068f0ba6a8dd5a475713 ++
      wordBlock 18 13 0x35636976535712cc4aa53b49735a6a4ccc2a33320d846032c60e6085374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible16Modes.m834.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 18 60 0x39e28eb1a3ae30eb9c4e119575155dc559435654d5c5459d31681dcc2a73302d44cf5173d4c0f5374d5ac75751d8277611ad8c0b6344d9a37670ad9d30b4062d4a8b5823500cd61335ccce50a39608e58a3a834eb8d3ae7538064f0993c6e4f5a5561355d4d59445655168055a1733169cca873322d4ac75341d5d4cb5aa390155803cca073361 ++
      wordBlock 18 19 0xb42d559d9695bd8a0139412d014bba535a453d6c56651674b5a00d68dacc2a33206ccc8361182ee88e585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible16Modes.m834.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span834 : BetaIrreducible16Modes.m834.Ranked models[3]! BetaPrefixes.p33 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))


end Seven.GateBits.BetaIrreducible16Rows2
