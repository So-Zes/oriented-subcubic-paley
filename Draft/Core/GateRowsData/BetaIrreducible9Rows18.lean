module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows18

def input0 : Chunk := ⟨311,
      wordBlock 18 60 0x1520454c915504554915b445794163585cd117650630218e0864851923464c919614658d196b4674c1a308691a1ad72302e8c8da32668ca0232c68cbda342e8ea863ba28f5863daa948da528096a265d949807662c299236668d9aa266b4ccc0bb3246cc99b3481cdc4b3749ced875159d45c75710d5c4b574cd5d475754d9217691a9ab2b6302 ++
      wordBlock 18 54 0xd607a501e9585b501ed511853001511854c6161185b5c1b6486d948dbda524695b5a5b5c96e92602d982b663829ae2a6b8c9ae926c649b6ab3226cd5073636cdac73732cddc75246d58db5654d5bdb5b5cd98376754da46032660cb9832f60cc0834c60d3b835410d6b439020e60839920ed843d610f6a852f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m3252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨312,
      wordBlock 18 60 0x1540c55491644c594318c0863821932465491952c66ca1a21469851a67632268c8da32468c99a32808cb1a32e68ce8a34a98ea863ae18ed863cd28f38a3cea8f68a523694a0252f29686e5a899807666ca9a86e6a889aa266ac99b0b66cadcc91b3266cd2073712ced87511bd456f5173d540f5712d644f60add9a2366cad9c2b691accc0b6302 ++
      wordBlock 18 57 0x650bcd83b3616ce54754c10f6b452461744c5d531b6546da51b6b630ad8c6aa524694b1a56d696d6e602d98902638298e8a6b5b9b6573226cd5073636cd9db3941d491b5636d59db56b0d5b5b5951d656f612ad9203681dda4636959dad2f6b590c91832e60cbd833020d3a438460e31838d60e50439920ed8452f61530454c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m3252.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨313,
      wordBlock 18 60 0x1644c59531656c5d9418910636419324654b19b286aca8c0ba32368c99a32c68d2063a268e99a3a898ea863ae68ee8a3cea94912527494bda548195bc65a1b96a265d94989126a1b9aa226a899ad733246cc99b3481cda273712cdd273b61d40cf511bd45735233d49135333d4d135363d52075712d5d275754d62075913d8c0f6364948ce6aca ++
      wordBlock 18 60 0x980af612b0d4003cd11940c69031b3486d921b6506da21b6a86dac94e125a9996d725ba49755263849a82e6b5b9ae2a6b8c9ae8a6cea9b64a6daacc89b3236cd50736cacddc73941d92036503d952f6880da403691bda56f6b0a0c99832c60cb9832f60d30434e90e34439410ed843ba20f5843da21491052f614dd054c91540c55431552c5794 ++
      wordBlock 18 2 0x19420650b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m3252.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨314,
      wordBlock 18 60 0x1654c595b166485cd11765063a519234658d196b466ca1a67632808ca163a898ea863ae18eb8a3ba28f2a23cd28f38a503394912528095bc65a8997652601d989126a899ad726c2d9b2b73280cca173300cdc4b3b61d40cf511bd44cf515bd49135280d4c035344d4d935712d5d335754d5dc75913d9237670ada40b691a98a166acad8a17674c ++
      wordBlock 18 50 0xce05465081b3ab3225cc8d435000dbc439850eb843ce9154005d13194006d958c6aa32258ce9636f18f096501b94e125b5c96e925c239755260ad9ae2a6b8c9ae726c259b65732a5cd21736b1d80b7681d0ce9435ad0e6483b610ee883d610f6883daa14dd05444156105794163485913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m3252.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨315,
      wordBlock 18 60 0x1540c554c1561058d61640c59131650c599217650630218d9063a51923464c91963465ad19b2868d28c89a32468c99a32808ca1632e68ce8a3a898ea863ae18ed863ca89491252749686e5a8996b265d9498b0a648d99b2a6a1b9aa226a899b0b66cadcc91b3285cd2073712d4d935374d540f5712d644f6364d9237654cda46a6285d8a176302 ++
      wordBlock 18 45 0x65081942f360ece54756161b65633a5949c2538494e925b5b97552638498e926a0b9aa666b5bcc89b3541cd8db3676ce5075444d58db56d6d654f595bd6c6f6918da56f6b4b0c99832f60cc0833a50d3a435ac0d6b438460e31839920ed8452f61511054c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m3252.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨316,
      wordBlock 18 60 0xd50435ad0e30438d10ed843ba20f5843daa1530454c91540c554315e5059531656c5d941921464c91961465ad19b28695b1ab286b5c8c0ba30a98d2063a898ea863ae28ee8a3cd28f3863ce98f6aa50f195bc65a1b96a265ac997652601d99236668d9aa266b5ccdc4b3749ce2073b61d540f5712d5d275754d62075903d644f64859ab2b674c ++
      wordBlock 18 56 0x1942e5446d585835000d6143ce11511865031a40c6d921b6506da21b69230368c3da36368dbda5b5c96e925d54980b6609d982b66a989ad6e6b8a9ae326ba29b1926daacc1db3480cd5073636cd9db3941cea875076d58db56f6d6a275b1bd6d736503d952f660dd9d536900da40f691bda567695bdac2834460d31834ee⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m3252.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨317,
      wordBlock 18 60 0x1644c59431654c595b166485cd117650630218e8866ca1a21469821a66a32368c99a32808cb1a3a898ea863ac98eb2a3ae28ee8a3cea940ce528094bda56f196a265d9498076628098b0a6a899ad726c2d9b2b730adcc91b3712ced875033d446f5133d456f5280d59d35712d5d275754d640f5913d82b76688d9b2b670ada46a6acad8c0b674c ++
      wordBlock 18 52 0xcd83b36160eb843ce90f6b4524614c005d1318c006d951b6b630ad8c6aa36f69406e524696d725ba497552602d98e0a6b8a9ae326b9c9b0966c649b6573226cca833636cd9db36b1ce2175246d58db612ad9c43695b0c91832660cb9832f60cc0838c60ed843ba20f5843daa14bc852f61634858d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m3252.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨318,
      wordBlock 18 60 0x1640c591316504595316648638419324654b1a21468c21a408695b1a60a302e8c89a32368cb1a34818e89a3a668ea263aa18eb9a3cad8f3aa5244949d252f6952065a1b96a265ac99704e601d9aa266b4c9ad726c2d9b2b7302ecc4ab3266cd20734a9ce40b3b61d40cf511bd45735233d49135363d52075503d644f601dd82b76303da46a5233 ++
      wordBlock 18 60 0x1942f39510d4003ace0f6b45d131764864881940c6cd21b6546dad8ee9252c694e125aa196d725ba49754e602d9827660ad98e126a0b9a9926a989ad6e6b8c9b2973076cc89b3236cd5073912ce5075912d6547595bd92036503d952f681d0c91832e60cbd834c10d3a438d20e50439820ed843da20f6a8524414bd8537414e1054c91540c5543 ++
      wordBlock 18 2 0xce054652b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m3252.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3252 : BetaIrreducible9Modes.m3252.Ranked models[3]! BetaPrefixes.p331 111 119 :=
  ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible9Rows18
