module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows15

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x6c3d9b8d26eb25d88576345eacaad526bd61b456edd64b911ae4ceb953139024f0b53d644f6895636559d956d15640d5d9459d25681b5a469695b6e101b9026ee91d03376101d8807640de8407a201ea897ad72b500af68ad033b5102d500b744ae01db9102e48db9401eace4e20139035765566ce6c0adb9036ed8dd0357807ad035b5216dd95 ++
      wordBlock 18 48 0x565655d10780aed01e5b6a96dac7686ed44655e55b0336e44dbb4b74075d8d6ac0ced01db80bae54b5606d674c5b0b5d88176991e1ad7a64ab446af44ad074b7346e4444f6953dac5644169005a40db90076441e9037a461eb1bad202b485ad2a2b5adaf6953d63562056885⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m1866.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0xb5526dd64b911ae4cebb59032660cd9034810d2a43902149d054811640c59921891064851932465491a56e32468c99a32808ed863da28f6aa524494a0252f697652624498a026a899ab266b4cad402bc64af68abdaab41dad500b8076e440b9236e500148d63303af58c39031521462461a06e3b6394c025d959891a63009ac6eb02bb5216dd95 ++
      wordBlock 18 49 0x642b9b6b2d44616074642e16216b033b4076dda5b80b833a2163465cd1b734434850e10039001491858401644068401a20069001a40e32608f6965246949c25d929ad2eb480ad216b4a8af696e4880c8d852331606c5995190b633028f44a5d139a87a6ace9ac6ab549af586d15b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m1866.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0xcde4b5285d4e935794d86b763a46c6b5b8406e201b9026ee91d84076201d91376649e8407a201e9027a469ea89ad102b481ad2a6b500af68ad033b5102d481b5402dd12b9102e485b9403302ecc99b3280ccc033364d49135274d4a035300d8077611bd89136280d8c01eaceaf58db02b6e40dbb6376349e01e7ab26bd64b40d6dd95b807b66ce ++
      wordBlock 18 53 0x2d01ecc0d7602b76d66d01bbb6b736f2cdbdb501bd80b5d01d7635ab033b4076e02eb952f3033cce97602e6ee89d8817a216b446b7346e444ccc0b5303d9c4b674c7a40deb4bad216bda5d491b56d66c3d9b8d26eb25d88576655dac97a119e8d2ad40ed15bb5526dd64b911ae4cebb5933303ccd8f33a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m1866.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0xd0b8523316654642d19338681d8cc0a523596c6e6a1e9ab3a6b1accc0f3363cde4b5285d4e935794d86b763a4d9e4832660d20452741520458d21644c59921891064c91a408695b8c91a3da28f6aa52449734a5d94989126ac99ad33302ecc2b73266cca035244d4a0356d1d5bc762808cc0f57950e40c54851891a33008ed8e624698c036246 ++
      wordBlock 18 49 0x23a60cc0d65b5c9b6b336f2d59d0581d190b864468ed2e3d639ac6333a5d4077602e0ce8858d19686e5cd19ab2b30a9d4c0f5749d9a37674c0d21438400e40052461610059101a20069001a40c69188c9823c648f69652409491a52709ad2f3260d49035246d59db56d60c8d83363⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m1866.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0xd4a175794d86b763a42d0b4b4812d2a4b5002d6b4bb612ee90d48135400d6d135c48e48d39400e6ca3ac6ceb4c4e10139024f0b53c644f5913da2558d956d156101590359b2968405a409691a5a56f3280ccc033364d40cf5244d49d356d1d8a0363003911958852d100ba642ed8cd44035214e6ce4e2013903562016880cc0af601ed891b66ce ++
      wordBlock 18 45 0x136355b0acb6f24dbc958d1cdbdb63033ab3b33a5d4077602eccc0b611ad9d30b48535b58eb4b55b595cd2576496903d49035246d49c352f6d5b5b56f22d40cba66358d4d79536990e4443a9913c2b4f2a53d63558d558815a07968465a2173303ccd8f33a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m1866.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span1866 : BetaIrreducible6Modes.m1866.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))


end Seven.GateBits.BetaIrreducible6Rows15
