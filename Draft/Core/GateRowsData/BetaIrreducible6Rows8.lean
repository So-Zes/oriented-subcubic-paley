module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows8

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0xb688442b115304b4c136b216d1872a61d1088bca26f2c456711acc5e531b59c8e97291ad06ab474c056b418d206460227008d90295b109c042f6112a044c91152445ad86d721cad876b2227088bda4a8992b264cadc5b5b1712c856f4270d1a2746f28ac6b23a2d06b0142d0606c2236108d8442d86c6e1b598ac6e4274c5e4b23a4d06b74274 ++
      wordBlock 18 47 0x1d12906b44c2b0b59210ad883da23a5903db191bca46f295bd08cf468d88468142b130b6111bc664a2035888d6423390bcb4688089d02276109da2274889da23a48a9922ba48b5924276c88db2274c89db2636c99db4276d18db4676050b818d106d64223508bc826f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3810.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x532a31159c46b314a9c6d6723a5ca46b41aad1d334b4c250b495ad2686c9b1b26d70aa1b2ac6cab612ae90c42d312a0cb4b4606d19184656d1dac498d926f14a06d29184a56d2da551bcb102ec42b7111bc456f16d6c5c4b2035c846f215bc89c326f1d00cf40ad319d11ca9c8e8896d1299d8a6f22a990c67649bc9291a51a2716d1c5e4b26f2 ++
      wordBlock 18 53 0x14233272b4ccad48e911794488d92364d16b0a0762a998ac64301db15add16b49b18298d4ada54607926354a0771710c64634688312b4c4c931a24ca8932b2518d2466491d1249bd946f6c81db20f6c8bdb2676d09db42f6d19d8a6702a468ab1a2b688c5ac319c0cdac465654274519d1468851d314b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3810.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x358d4d79539110ea1e4f0ad3d63558d5588158919668d5a07968468cc0a3c2b948d65303952165d139807a6ace2d0b4b5002ee90d50035bc4d71235e48e6ca3ac6ceb5c4e1013c644f5913daa559d95d945a06d68405a56e3b618f2b6523694a0252f698a026ac99ad70b4402e990bb6339b3938804f2b55d9559a2566ce8ed8e53009744a5d95 ++
      wordBlock 18 50 0x3634933a499524d9103a46152705744d62408e99a3ca899220e84654a14ba6035118d67036100e8404ca01388554a0166888cd8e3500954025d1098c0e6b183644ceb1a4c9995674589123ca9952065cd199234e4c939a24eb5955bd957925744a3a648f5923dad2d0acb4462e40cd035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3810.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x76345e2467a119eacaad40ebd61b8572e4ceb9532e6ce4e4093c2d4f5913daa558d9567655bc558405765167495a06d68406c0b9b0ad6e101b8806e991bb616ee91d033741d9e8407a469ea897ad72b02ead102b4a9ad402bdaab5102d500b734ae01db846ee4c9b940158854e2013cad562015d956e40dd0f678079eac9af592d035b5216dd95 ++
      wordBlock 18 57 0x1d446b5e56d674574416b1b6d0b5e500ac6b2d792b9d313a64559c15d135ad656b5b75101e81dac6aad676793393ca859a216a89793253b61559d16b5c6ee89d481ad11ad074b5bc55712563495cd257449d9107a06de9187a46de95b7a86deb1bac2b6d480b92213b634f2a53d63558d5624659a35681e5a119d0f175215d885⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3810.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x8f0ae5035948d6528594c0e5d139807a66ce9ab3a6b1aaf586e15cb911ae4ce0cd9033a40d2a435ad0e40854811634859131664862441923632668ed863c2d8f6aa527494a0252f69734a5d949aa266ac99ad72b500af6aad033b41dad500b744add94b9100342b148d4681e8cc0ebd630d0b462468cc0253009744a5d9598c026b1baf592e549 ++
      wordBlock 18 60 0x1511ab880af2a2d880ba20058d68ee8a50f69aa22b0a9b6442d912ba462e91b1a87a611b9ac62e159ba56c6b5c8f2a65233ad11ab902b41d2d0f1b644edcd1ba46834400d2a035000e10039001510058401620063001910065001a10068801a46233a48e9923ba48f1923d649764ab0adad6b6bcadb5202dd920d0b83b63148cc59951933a302b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3810.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0xcc6ab3303cce8b3903ced8f5485d5e51b02e6c2b5b9026e991bba4740cdd84076201d91376649e01d7a101e8807a469eb5cac0bab440ad2a6b500af6aad033b41dad440b5206dd12b8076e500cc0bb30adcca033300d40cf5274d4a035300d5bc7611bd856f6689d9d25b02b6ed8dd8d278079eac9ac0aed035b7656e549cce935035d807b66ce ++
      wordBlock 18 40 0x6f2a6d674dac69bd64b5e4b6ac977346e74ccee89e15cac6aab444b59db50f1d4c09e885ad11ad074d4c0f611a7a06de91b7a56eb42db520350f6d48db6240743c5d88576345dd957ab2ab903af586e15cb891ae446b933ae54c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3810.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x8c0ae3c2b940d6523594a165303952165d139807a66ce9a87a6ace9ac6b31aacce8b3903ced8f5485d5e5032660ce9034a90d6b452741932465491a56e32668ca023cad94a0252f6989126a899ab266b5ccc0bb30adcc99b3280ccc033364d40cf5280d5bc7611bd89136689148d63303d5e5452361891a33008ed8e530098c026b1bcc0af6246 ++
      wordBlock 18 60 0xce2146303941db5840da100654b8c2b63ba2943db3880d48cf58800f0ac64469846e65009ac6359928c0ba548197347668dd9d336b5c0cc0034400d400527014c0054401540058401620059101890063001910065001a10068801a46233a48e9923c648f5923dad949c35076d48db5270d59db62400cd8c342e0ed8c52331765464ce19b38681d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3810.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x2e40cd035359d0dd954f0ad5035558d5588158919681ecc6ab3303ce40f3b63d5214b42d2d400bb6135204d6f139400e6ca3a86ceb1b3ad713c2d4f5913daa55bc558405765166ca59d25681b5a101695bcc0bb30adccc035033d4a035300d5bc75712d846f6280d9a2766ca391195885d5e54ba64359d8e6ce4e201588057655668959b3b5792 ++
      wordBlock 18 50 0x2f2b4dcd239a2133a4d51035670d9100d71037448e68d3ac635074d52035500d92236500d952552852e980bc64359c132804e2156280cc6b335add6648bdaa3ac693266559d334a9d644f611ad8573674cdad70e68939b24eac93ad655792573495d1259b2752f6d59db56f6d890366c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3810.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x28e94aba2308ccc5ac450b9144046565244049525454b519d218d68734622f28a076488024078902e256b49792264609d94276b0a035298d8a918300ccc5ad336a9101e4656d1b5c470b5201d480d522704a56d2d64500cd427051d2614a885b5a22f689bc62a1b900ae42f6912a24ac928e89454c86344a91a2b688c236509d14b4c852a616d1 ++
      wordBlock 18 54 0x27441136446d912a608932626c9903ca468828468c1ac308d4cd9444565142b46d854074842a620f289b2a281e25c40ab1831e491d644b1814670872a22ac990bca4a8893348902b2644cada4300d5102b440b5201e4856d22664ad712b63501d94b49842b616d28807a20f6900d640ad903da448d9132493a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m4782.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0xa8bdaa91bb0bdac6f64656525495152d90a965e51a6896ae89c074706b1c68871e4a9a64a7346a11aaab25101e4656d1b5c470b520354898126764a56d2d64500cd4270519d9474952d2d91ad652a1999267651c1ad736aa911ba64429d12a9bc6a918b09c2c4c9b1b29454c719d2ab1a509d1442d515254b4c699d9ada2709d2a91aaa992ab1b ++
      wordBlock 18 57 0x19a60470ad2a60649819266656b19ca868e95a48569235aa66a49829264a499a9d13b133ac903b244ac913450ad1b6165e559ca968e89c68da6346a2f2b0912c674b2b392d61646b1aa606aa25c99272a229c64a7442c0f2b3449102b440b5201e4856d22664ad8d4035656b59daa689d9ada4716b5cdada5c4a991ba899aa274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m4782.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span3810 : BetaIrreducible6Modes.m3810.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span4782 : BetaIrreducible6Modes.m4782.Ranked models[3]! BetaPrefixes.p33 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))


end Seven.GateBits.BetaIrreducible6Rows8
