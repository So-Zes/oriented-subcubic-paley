module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows3

def input0 : Chunk := ⟨10,
      wordBlock 18 60 0x2a864aba12ae90c42d31220c4a831420c5ad318d8c6f231c48c7923282cca1b32c2ccb1b45959167645b59181b461011858465611c2c47151267649bc527494a06d28404a16129584b0952c644b1952d644b6954632519c946f251d254c2a530b7102ec42bb111bc447b115ec4d9316d6c827720adc84772260c89c32280c8a832360d0ac34689 ++
      wordBlock 18 44 0x471a91cea4b394a40d29220a50829634aa1c2ad70ab9c31620c6f132b24cb8b470a91d92476a946c951dc548505244149135254f10eec49831266c5b4b2266d01cf42f0d1b2746f1d1dc494a8256a0961625b58971625e489b1b290b4a500298d8a6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m1063.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨14,
      wordBlock 18 60 0x39b28eb4c3ae70eba44d8d936764dd2538404e4093c2d4f1893c644f5893d644f689563655d2557715604d581b5610159035650d59535656d5d545765166ca59d25674a5a06d68425a409695b5b0b56c645b59232268c91a32808ca1a32e68cbda3a898ea863b618f34a3da294912528094a1252f69686e5a8996b265cd49a86e6a899ab326cad ++
      wordBlock 18 53 0xb4852d504b5852dbc4b6f62eb84db5c3ac2d36f14f69556165595956d659e2968c25a40d69435b6a96dad8f0963ca59491a528694b1a538496d6e5b5c975525d649aa2e6b4b9b0b26cd59b3aa6da29b6a8b4812d404b5ad2dc48b7922ed84bba12ee90d71135e44d79236c6ce40d39214e50039634e5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m1063.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨15,
      wordBlock 18 60 0x59d25674a5a06d68425a409691a5a56d6c2d5b591b0766c2b5b8406e409b9926e991ba896ea85bb616ee85d033741d9d8407620dd9037664dda8978075e09d782b5e19d786b5e8407a109e9827aa25eb4c7ae32b02eac1bab076ac3dab4c1ad326b500ad406bc64af38ad033b43dad11bb44ced501b7152dcd4b744ae01db846ee485b9336ec64 ++
      wordBlock 18 48 0x4dcc5d09e6c1d5da9cad606bce5b417ad11e4f0953da55585956d65b6a96dac6c0d9d98376971db5c76e71e8437a40dea8b7ad2eb485ad416bc65af696e58dbb3aaedaabb6b536364e4093c2d4f1893d62558c5563655b4557715610d59135650d59535656d5d545765166ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m1063.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨17,
      wordBlock 18 60 0x1a30869021a468695a1a56c69821a66a32268c8da32808ca1a32e68cbda3aa18eb263ae18ed863c2a8f34a3ce28f68a523494a02528494bda5a1b96a265ac99734a5cd497652624498a0262849a8726a899aa326ac99b0b6b06eac1dab0f6ad206b4a9ad306b500ad406bc62af44abda2af6aad0f6b446ed440b5402dd94b8076e48db9336e505 ++
      wordBlock 18 51 0x26b8b96a6ed05eb447ae02bb84aeec6a14b1869031a50a3c258f296524694a1a52c696d726a8b9ad2e6ca59b3aa6daa9b6b6b505af196bda5b9036e4c5bb18aec65bb4a832660cd9835411491052f414dd053841530455491644c59531656c59921664c624418e9064851923465491963465ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m1063.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨21,
      wordBlock 18 60 0x7a109e9827a649eb4c7ad71eb8c7ae92b02eac1bab076ac3dab4c1ad326b500ad406bc62af34abce2af3aad033b41dad0f6b446ed133b5102d481b5306dc54b7192dcd2b7352dd12b7652e01db846ee48db9336e505bb192ecd2cc2b730aecc99b3280ccc033306ccd933366cda273712cdd275033d446f515bd4d135689d82b766cad9c2b674a ++
      wordBlock 18 42 0x76971db5b76d71db9c7a20dea8b7ad2eb505af196bda5b406eec2dbb3aaed2abb6ab32e6cd8db36b1cdbc73771d406f5286d5b5b5716d80b5b0766ea85bb616ee85d0767610dd8807644dd99376991da8976e91e01d782b5e19d786b5e840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m1063.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨22,
      wordBlock 18 60 0x18e90648d1932464cd1963465ad1a308695b1a608699a8c89a32368c91a32668ca1a3a898ea863ac98eb863c2d8f34a3ce28f68a523694912527494a025a1b96a265ac99734a5cd497652624498a026a1c9aa266a8c9ab326c2d9b2b7302ecc2b73246cc99b3286ccd933689d40cf511bd44cf515bd49135274d4c035711d8a13670ad9c4b674a ++
      wordBlock 18 40 0xcc4d730b5d82af612b0d61452c61a10869031a50e3ba18f0963da596d726a8b9b3aa6daa9b6b73346cddc75306d5c5832660cb9832f60cd9835410e408524414bd8536414e1053a41552459131654c595b1664c624418d106364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m1063.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 18 60 0x390b4e48539234e50039414e58d396b4e6ca39c28e7923a86cea1c3ae7136764dd2538404e1093c2a4f1893c644f6895636559d956d15604d581b5610159135654d595b571515d545765166ca59d25674a5a109691a5b593302ecc2b73266cca1b3364ccd9b3689d456f5244d49d35280d4a135344d5a2756d1d5c4760add846f6244d9c2b674a ++
      wordBlock 18 43 0x360ab2d214b6f13ac2ceb4b4dbc536f64f1953da55585956565735168435a40d69435b6b732e6ccd1b36b1cdbc75286d4c1b56d6d5bdb57162d204b5002d404b5a92d6b4b6362dc48b7922ed84bba12ee90d63635b44d6f135e44da1b36c6ce40d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m1063.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x93354902e250b495ad25b58979226c6ca01d28474aa1c2a884ab1b2ae8cada5310b4c5ad31828c63131cc8ca1b32c2ccb1b32d2ccdaa44579163645959167645d59181a4606d195b470a91c544807526764a06d295b4b0952c64500cd460a518c610ae848da128684bda1c14870aa1cd5888da22f68a8722c2d900ce423692a264ac9498c64c2a ++
      wordBlock 18 60 0x26609234491304981a26648999326e8ca48d29434a58529634aa242aa64c48d312a4c91332648c99332a2519124644d1d12476a9223448d91236649d392ce55214d49025240d49135246949535264d4d928499a12a684b1a12e684d9a1c6c876aa209d8899a24cd8a9922b5c8ad922c648b59240ae903d644299122644a99132644cd91bc64b8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1063 : BetaIrreducible20Modes.m1063.Ranked models[3]! BetaPrefixes.p33 5 12 :=
  (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))))

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)


end Seven.GateBits.BetaIrreducible20Rows3
