module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible3Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible3Rows1

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xb9a37443054e303c6c79c433a615022b5458ccb899ba54e96a1114ae2c2e58ccc2a1c223994774b0a06178ca1d985d335aa655c66c5039d2ca1695002c6c5e48d8d9ba44ceca06d420295b585ab59183b31ad7080e649d3242368501286e544cac9995b446ea64d500b9a58a031b26689 ++
      wordBlock 15 60 0x5a24e86dda4bb5b848109921b24a3594c92d9260f4cce9b253692a16d4f2aa3570b6e56dccebb4976b711b62a9c5ed8d6731b6676cda59bdb381e7632856540cb1a9710343c98d540f284652b2b18183a30a9708ce215ccaba607510ee8a11ac28585e52a22615ccd1a1e5446aa2354ce ++
      wordBlock 15 11 0xc6aa878e15c2a9258acb44a6c95200a4494c92c1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible3Modes.m438.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 40 0x523509d2568cda22d125bd8d64a6094d92a6496892dad94c92d6e5b24c129ac850a4a82963234326e8d319274e5034a10d6164234850d286666a942d2b5a5c48bc9295b58c8b59217b4a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible3Modes.m442.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 41 0x1b4c85c12832531cd952b00a3494802c525a250b025524b6499493590ad4171634390a1250e26724e9ca10d6162c6284692a30a8015ad2c6c686cdd226365036a56d6b2423685010bda656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible3Modes.m442.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 42 0xdc642c696993688b9b1b643712a6496892da484812b926c91631374298c542114292b525e44d0ca67252b4b18a14342f494332b3266a942d2a0058d8b891ba44c6c9d254202c2d5ac908da544ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible3Modes.m442.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 50 0xb671b5936c6a40d48829905b2ab6b2123426086c12d8e642cd959b585200a5695802d125bd8b9b1b4951a4a4016292d125b4909da5324b4996b732926d242f02e226c653392c6299585400ad69b1b374899d93a4a84052b70a0217b4a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible3Modes.m442.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 41 0x26f295a336b0d649b094deca3494a029925b492b925adcb6499c93648a809631951650a4ad4971152b4b58a14342f494332b3266a942d2a0058d8bc91b1b374898d93a4a95b585ab59217b4cad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible3Modes.m442.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 15 40 0x5a2b298e6114da229005a24da49b645324b6496d6c27694c92d265adcb649ac936494ac1b1937469d3940d2843846930b0a1695002b5a5c48bc926364cec9d2540dac2d58c8b5921404a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible3Modes.m442.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 15 38 0x2ed16234cc659b45d0dbb5bb85b73b6ed6e02dcced9b2737b6776615d41ce88ed4cdc23b8d998d5b84374c6ee8ea82dcd5c2bd8a1b3473076615ae649d44d0f6a99371931b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible3Modes.m442.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 15 40 0x70e4e86dd2dbb5ba0b772b6ed25dadc54998db36966f6ceed8a131b3671660eae10dcc83a637519447aa22d4c8b8c5847b0af6306ce9cc2b58d6b8407100ee9287b5500b8c9734ae896364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible3Modes.m442.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 15 37 0x5dacc62199cb354b02d70a4ed26e16dcedbb4980b731b66b6cda4e109dd0d0f5a23d5322e315cd5c23d8a1b1833076615ae101cc93a89774941daa205500b9a5744b1b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible3Modes.m442.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 15 33 0x3b4976b77692ed6e6d2cdece10aa80e28460eae20dcc8511ea88b5322e3160abc60d8d83388b0ad635ae101d323a89774941da87b5c64ba25856f344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible3Modes.m442.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨22,
      wordBlock 15 38 0x1816b03672b6ec6dda4bb5b771340dae16dcadb9db764aed2602dc46d8adb17b6636cda4ea2ea80e74a710743d7055e360cd1d9c45cc93ba4a2375326a805cd2c2378a031806364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible3Modes.m442.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 15 38 0x2ed13b1b7692ed6ddcdd036aa1370b6ec95dadc25b98db3bb511d6156c6adc21b883774782af0af6360ce239d3983b38807324e991d44d076a2375402e325d12c2b78a031806364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible3Modes.m442.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

theorem span438 : AlphaIrreducible3Modes.m438.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span442 : AlphaIrreducible3Modes.m442.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12)))))


end Seven.GateBits.AlphaIrreducible3Rows1
