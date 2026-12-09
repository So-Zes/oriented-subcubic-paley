module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows13

def input0 : Chunk := ⟨52,
      wordBlock 18 60 0x1256c499212d2e101e840ba121e848ba123684b5a12f6852a21a9886b5a1cad880762035888ce2a1e8aa222a898aa622aa08ab862c1d8b0962c2d8b296402b900ce422b90bda44a892b264cada41b2906ea41da90d6a43ba911aa446e9440a54a29cd2a744a9d13a81daa11ba9326a518b046ac12bb04cec470b332acd130a564454b8687a4233 ++
      wordBlock 18 46 0xad32208db0c4c12e608d702b640ae9044e91234448f1125cc4d4b8489a1aa0892222c9da419a9266a51829900a73aa9d2aa8192a858aa402c10bb044ec913b340c12f6063481992066541b5c08e9025610a3c4299d0ad642b610b69443731132448ca123c8494b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 60 0xad844373116b446ca11bc84b4b8407a102e848ba128084b5a12f6852a21ad6870b6221d8889622a588bda2a898aa662aa18ab262c1d8b0b62ca5900ae403390aa242f6912a246f2928ce4a89932b6906ca41da90d6a43ba9518a54a29c54a71829c68a734a9d18a74a2a074a81daa518ab462c11bb04aec133b1102cc688687a2235908ceac60 ++
      wordBlock 18 42 0x9d3046d19084e46d1a9990239d095302b5c0ae9046f111d244ac98435a12e68689a1ca088a762c8d8b27646c9933469066a518296d2a5c4a9d00a8172a064a9422c10bb044ec6c9b1bc6cce9b340012d604bd8179408d9025a509bc42b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 60 0x1232848f21252c495b126aa101e840ba16d68734a201d883c6222588a1622a088ac226358b0762c258b0b62ca0900ae4033908d642b09332a905ea41ba9076a43ba911aa446e9444a51ba9518a54a296d6a71829c68a734a9d13a74a2a076a89c2a440a9326a518b01dac0f1b046ac12bb04cec270b11a2c470b1326c4ceb1402cd13056b2ac60 ++
      wordBlock 18 41 0x298d8738a208d91b44239d09530258d09e9447491254c49738585a1ca088276268d8b2362c9d91b2646f19304e9066a519aac58b03a6c10bb044ec6c9b240ec913b342c14ee0656c19920665423640958425a509bc4295b0a67445ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0xb240ac91004e5013ac053b815ad05b58199206d70236308d9023a40969425ad10dcc43aa1152446f21232848d2126a84b4b8407a102e8487a128084aa212f6850ba16d686b5a201d880d62280898d62a1b900ae403391a2246f29286e9076a43ba911ba511a96d6a5c429910a81d2a076a846ea270a99c2a918b03c6c11bb04aec4c910bca4233 ++
      wordBlock 18 51 0x2b4c11b46208d89a9646d104e8813aa05e4819aa08d70258d0967427a50ad702b630ad9046c911d2612a084b9a162e8685a209d88a62241d89236268d91bc69066a499a9466a51da9900a8172a05ea919aa476a9982a6c9aa102a858aa1c2c0e9b0c0ec446b11dac4e9b13c6c6c9b1c22c710⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0xd1dc74902d244b491ad252f495bd2c6d90ad6465191aa666499995669719a5e669999b94681d1a07668675a1a56a215a99d6a999aba46b695c076702a5c992736aa905ca41da90eea446e9446a51ba94eea5b5a9cd2a744a9d13a81d2a11ba9326a6f1b03c6c133b1326cd13c446b111bc82b7211bc85732364c9a3740add05cf4303d1a274b4b ++
      wordBlock 18 60 0x64999946e669199a5668235a88d6a2d5aa5c6a979acad709d9c982a419a9466a644a991ba73aa9d2aa8172a264a89d2a466a9306a4e1aa46ec10bb09dac2f6b13a6c6f6b23cac913b246ecd0bc444b112ac4c4f1354c52b7191ac646f20a5c85272333c8d73248dc9a97295bcad8f40b1d02d7410ad044f4313d0caf44add152746a9d1ac746b5 ++
      wordBlock 18 6 0x6468a9ce2b0347214ccad334751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 60 0x6b695c076712a1c84072221c8a872649c9aaa417290eea446e946ca54629528a5b5a9c60a71a29d18a81d2a076a8982a270a9182a518b04aec133b09c2c2f2b1102c468b11c2c508b19c2cd10c4aa31318c4d9316a8c64431b5cc846f215cc8a1722b5c8c632688ca463414bd05cf42a8d0ac34373d1c434712d2d2d91aca7442ac60c5c434688 ++
      wordBlock 18 51 0x193a2a439a92e6c95332b4cd054d9a5668691a48d69695a888711c1c8b0a4b5a9460a8c62a508b0c0ec902b2442cd08c4a831328c62a32164c923726a0d044f42add0c4f4902d246994a8656b1985e6620198a8666499a6666e519b9c676519dac681d1a07668e95a8586a1c1a8986a999aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 60 0x701d9c0a9702b5c1ad72101c87072221c992726a9ca8972e29cdaaa417a906ea41da90d6a43da9446a53ba96d6a71529d12a81daa270a9326a918ab192ace1b03c6c270b0bcac4c9b19c2c6cab1bcb10adc4a0312a8c4c431318c6d73209dc82d72161c8a832300c8c6326b1c9d272771ca4632b59d02a740add0aa342b0d1a374710d1cc34749 ++
      wordBlock 18 57 0x1a59da738b1b12cad31926666e89a08d696b5a8886b691c85072e6a9066a4b5a9318a519a9d2ab0c02c910b3326ccd1c4a831328c5ca3248dc9d332764cad272b5cd02c74149d05c74310d0cab4902d2d25905e641b991ad661019856661799898662a19992669919b9c676b1a07668675a1a56a101a8586a1c1aa646aa85aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 60 0xa51b29518a54a296d6a635a9c60a71929c68a7462a260a91c2a4c9a93c6a500a9462a670ab462c270b0bcac470b1326c500b140ec50bb14aec6cab3442cd28c4a0312a8c4c63135cc5aa31910c8a032285c8a9722b5c8c632364c9a232918ca5672b61d0aa342b0d0c0b4330d0ccb46a8d1c434712d1cc34b4b6a981ca88a7442ac60c5c434688 ++
      wordBlock 18 60 0xb2347254cd254da5a56a221c47072141c8b0a4b5a92f6a5182a318a9162a508b246ecd08c4a831328c4dd318a8c6c4326a0d0c434328d12b7494bd256d94a8656b19840661199856661799898662a19992669619a6067651a8586a1c1a8816a261a8996a9c1aa886aa25aa986b695c488712a1c840721c1c8a872649c9aa729c1cca8a51129468 ++
      wordBlock 18 3 0x193a26963692e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 30 38 :=
  ((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows13
