module

public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows30

def input0 : Chunk := ⟨310,
      wordBlock 18 60 0xcc2d7610bd8c6059031a32a32668f68a5a0b96a265a9996b266c2d9b2366c9d9b2b66ceacc0bb3702cdd27511bd5a075741d5d27635c0e40c5485cc0af5035d4277660ed9b3833a40d61435ad14bd869431a56e32808ca823c2d8f29652b098a026a0b9ab273280cca8352b0d8c00398214e1055411650c65851a60b5344d9c2839431561750b5 ++
      wordBlock 18 12 0x96e126b849b6b3535c8e8ce5c9dcc0cc38801491865081a40e3260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m1170.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨311,
      wordBlock 18 60 0x8cac352461a62869928c8da3da2949125ac196b465c54975526b4c9b2366cad9b34a6ceacda2736a9cdc4b3732d444f60add9c4839030e54c558d8ed8e5d9598b9b302bcc4cf3163d40d76246d983b66ce0ce9052c61630864c119326523694ac252c69734a6a0b9ab273300d4ac35300d8c0032c60d30438c2153045953196363cea18b1a62c6 ++
      wordBlock 18 10 0xd415b50d61a3aa3a330d69458401640059101a1006903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m1170.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨312,
      wordBlock 18 60 0x1640064881942068401a40e3c858f6b33330d5bcb612bd852c32f60d52452741967465ad8c8ba3cc28f34a527496a265a9996b466b9ccc0bb3712cdccb3749d446f568915216621ecc4cf509dd807833440d6b452c61a50c695b94b1a6a1b9aa273300d4c035330d5ccb6300d9a2432c60d30438c21530463441a66b670a0e50c62c697057312b ++
      wordBlock 18 6 0xd3c66a449b6b336f2d80b83528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m1170.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨313,
      wordBlock 18 60 0x1640065081a40f610bd9d4435490e40868ca1a468698a8eb263da2968ce5a9996b265ad196b866b4c9ae333702cdc2b3749d446f5274d5a07608dd9c0839030e54c5485156365d959889a62e6cc5cf5035d4277601ed9b3859921a50e3280948da62809aa273280d4c0363000cb9853441550463441963632268f38b5751d8d13670a0e50e3a23 ++
      wordBlock 18 3 0x25a5cd407435a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m1170.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨314,
      wordBlock 18 60 0xd80bb606e0d21459108c9025216cc2975616d852c35619684e5a1b96a065aa196b865d54976526b4c9ae326cad9b32b372acdd273761d454f5364d5a07601dd8d903953152165ca598b9b3163d891b66ce0ce1035851664a32808ca823c2d94a0262809a86f3280cca8352800e60863841963469821a66a32e68ea863ae18f38b5751156165c15 ++
      wordBlock 18 5 0x350d69a9126daa9b6b3501d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m1170.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨315,
      wordBlock 18 60 0xd842f614b149d0590318e9065ad1a46a32668f34a3da28f6aa527496a265a9996a865ac1971526c9d9b34b370acdc4b3732cdd27511bd456f5274d5a0756f1d5d27635c152173133d427433a40d61452c61952469438ca823ca594b1a5cd29aa2732a0ccc035300d5c4b6300d9a2767490d30435410e30863841961469828ea87670a1561462c6 ++
      wordBlock 18 8 0x9ae126daa9b6b059101922065081a40f30a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m1170.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨316,
      wordBlock 18 60 0x8e8cc35a51640065081a40f610b0e408698a1a64a32368f68a5a9996b466c8d9b2b66cd29b3ab302ecdc0b5033d446f56810e40c39531521462e69765662e6cc0af3163d40d7509dd9b3833a41a50e3280948da52b09734a62809a82e6a99cc2b73300ccd1352b0d4c0362800cb9834e9155046344196363ae18f38b5751d8d13670a0e50f50b5 ++
      wordBlock 18 1 0x3535c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m1170.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨317,
      wordBlock 18 60 0x1644069031a52f3330d491b5656d84af614b0d52465ad1a62a3da2949125a139686e5ad19755262449ad326b8c9ae726c2d9b32b3246cdc4b372acdccb3749d454f5354d5d27601d0e40c39531563462e68ed8e621e98b9b3133d807b6246d9b3852c6163085992193063c2d94b1b3300ccd935300d8c0032e60d30438c2196363ae118b1a5c15 ++
      wordBlock 18 10 0xd435834f19b6aa6dacd80b7672ad4077602e0d6945900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m1170.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨318,
      wordBlock 18 60 0xe20059001922065081a20069001a40f5616d84af614b0c99839021640c659d196b65a3396a265a999ad326c259b0b66c8dcc89b3702cdc4b372acdd073749d446f5274d5a075689d5d27608dd8d903903152163b639889b3173d4277601ed817835ad1664869431a56e32808f0966280cca03530014dd055418c89b6344d9c2839438e88e5c15 ++
      wordBlock 18 7 0x69aa9b6aa6daccd8db367615676622e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m1170.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨319,
      wordBlock 18 60 0x9b6aa6dac97077501dd81b8348514b5b614b0e6a868ca9686e5a8196a865ad196b865d549ad326b8c9b2b66cca9b38b36a9cdd273771d456f5681d8d70395315214558d8ed8e5d959889a62e6cc5cf5035d807b62460d61435ad1664a32808f2b6523694a026280cca0332a0d4a00398214e1063841963469828c89a3ce2d45cf5751156163a23 ++
      wordBlock 18 3 0x69aa96d666a44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m1170.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨320,
      wordBlock 18 60 0x8c9825216cc2d75616d5bdb612b18e9232668f68a5a139686e5a8196b265d9498e126c1d9b0b66c8d9b2b66ceacc3bb36b1d40cf5113d446f5244d5a07601dd823454858e82e5ca59887a6246d40d7601ed891b660ed9b3833a40d61435ad1932632808ca823ca594a0252b09a82f3280cca8034e90e60863841961469821a66a3aa1156165c15 ++
      wordBlock 18 10 0x1646e6daa9b6b23a33d407760ee0d21438400e2005910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m1170.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨321,
      wordBlock 18 60 0x1a10069001a40f5246d595838ea1491059131891232f69686e5a8996b065ad1971526a5c9b0766c2d9b2366cad9b3ab302ecda273712cdccb5113d5a27608dd8d923a0b8ed8e5c259889b3173d40d7601ed983b66ce0cd9052c61634a3c258f2b6523694ac26a0b9aa273300d4c035330d8c0366890cb1834c10e30854c18c89862c68e88e62c6 ++
      wordBlock 18 8 0x1a3aa5b5996d725c1dd407760ee161005900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m1170.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨336,
      wordBlock 18 60 0x561c1680bcc2d73260ccac33328d4c40b4a92d8d8da133686cda3336c4cdb1b36e50db9c396b4e6ca39e4936364d99937714f3a93daa5606d5973575916c0d5b5716d64cc89b36a9cdac73712cdcab3761d446f5274d5a2760add8d9367122e82cd40d4e04d5c25576573163d817b66ce2d6b4d6164f09556165a16333642e88ce60e57055660e ++
      wordBlock 18 19 0x3622ed8bbb505ed8ca0bac936bc56cea5b6b336f235074d59d4e0cd3973d80bb60ee2d094e488394a15858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m1170.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨337,
      wordBlock 18 60 0x599bb606e3920159105a40f52c62d2a4b7aa35b44e5ad3ae1136764e6093da25656d6c255b1b16d64cc89b3266cdaa73712cdccb5113d5b4760add8913635c350d55c255991b3133cc5cf601ed8178b5002d614d50035c48e5003a86d38404f0953c6c5595958505a06d68405a161695bcca033364d4a035330d5c4b6300396155c542e88cd585 ++
      wordBlock 18 6 0xd417b50d639eab535c570755d85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m1170.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨338,
      wordBlock 18 60 0x2ea84d48135504da333ae9136364dd2539024e6093da24f6a9574155d2558335656d69025a4696c645b5116d4c5b57336a9cdac7511bd456f5681d82b7635c2e82cd40d5991b5035d42776246d9b38b5002ee90d500358d8e5083a82ceb0b4e1013c2d4f1913c6c5610168405a50f32a0ccd1352b0d4c0362805650f56b135614e60e5983b50b5 ++
      wordBlock 18 12 0x36a64db594f4095d5c2e8cce488cc2d75246d8c60b6362de08b7a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m1170.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨339,
      wordBlock 18 60 0xd491b52c62dcc8b7a22eb84d4c136e50eba44d9d938c24f3893cea4f68968c25b1116c54cc0bb30eeccb9b36a9cdac73712cdccb3761d444f5153d82b76244d9c48ba0b2ec0cbb634e54d5d955991b3133cc58f5035d891b66ce2d400d63635e48e5004e1013d64559595840561416840ccc033364d4c00e40d3ae315d54d5d44e60e5983b50b5 ++
      wordBlock 18 6 0xd415b50d6d854ce4885a40d694b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m1170.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨340,
      wordBlock 18 60 0xd5bcb612bd852f62982d204b4c12dcc8d4c135505362e4d95936764e4093daa5a3096d44cdc4b372acdccb515bd49d356d1d5bc7608d2ec0cd485398593813576556646cc4cf509dd8b18b5002d4a0b5ad35400d61635cc8e50039420eb0b4e1013c2d5595958405614167495a06d68405a50f3280d4c036280d8c0366893ae73670a57057312b ++
      wordBlock 18 12 0x5a0ad3cc24f40b36f1cdbc8bb33398b8b485392233330d491b52f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m1170.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨341,
      wordBlock 18 60 0xcc993610b2d204b7a22eb84d54139e4936764dd4537714f3893da255b456d445b5333226cc99b32e6cda073689cdc0b511bd456f5274d5a075689d8234bb0335214d58d39b395d9559b3b3173d4277605e2d400d50035e48e50039420ea1b3ac6d67495a1616943cca033344d4a035300d8a0366893ae3157515654f5173d5d4763442e88d3943 ++
      wordBlock 18 4 0x5a62b501d2d214e488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m1170.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨342,
      wordBlock 18 60 0x57617606e2d200e480cc2975246d8c60b7822de88bae135204db9c36e90e7823ad3139824f68957495606d699a5b0756c6c5b5316d545b5933246cdc4b3749cdd475153d4d535681d82b76244d8d90bb6335634e61639b3939535765566ced9b38b5852ee9138404f0b53c645a1033280cca833364d4a03611b3963557515604d5953356155c15 ++
      wordBlock 18 4 0xd88bb50d62d58736e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m1170.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨343,
      wordBlock 18 60 0xd5bcb614bd8a8363182d504b7322dea8baa135504e48d3ae10eba44d9d937494e3093da255d256c645b1b16d5ccc1bb3266cda8736a9cdc2b3712cdccb5274d5d056646cc4cf509dd8b18b5002d614b5ad2ee90d50035c48d73239400e5083ac2d38404f1b156565614167495a1016943cca0332a0d4a035712d856f63005650d5c54d9c28d585 ++
      wordBlock 18 7 0xda9936d653d02392215910cc2975246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m1170.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨344,
      wordBlock 18 60 0xcc2d732b0d8a60b6362de88bae1368cce7924d8b936364f3a93da255b456d4c5b5516d5c5b59336a9cdac73751d446f515bd5a075689d82b7635c2e82cbb032ed8cd485356353953576575035d427766ce2d400bba435400d79239400e5083ac6d3c2d5a50f3280ccd935280d4c03628039e28eb8c55d455953575535751d8d10e60e4e50d660e ++
      wordBlock 18 5 0xdb595b3a8ba332d214e488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m1170.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨345,
      wordBlock 18 60 0x350756903d491b612bd8c60b7322de88bae135304db9c3ad3138c24f3893da25a309699a5b0b56d54ccb9b3712cdcab3732cdd875153d4d90bb032ed8cd58d39b39382b4e54d5d955991966cecc4cf3163d891b66ce2d400bba435858d792394013840559d9584056141681b5a1033300d4c035330d5ccb630039634e78a3ae33575157057312b ++
      wordBlock 18 2 0xd435b36f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m1170.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨346,
      wordBlock 18 60 0x392213dadcc9833264d84af614b2d204b63635504da1b36e70e48d4d99936764f6a9581b5656d5d945b0b56d445b5316d5ccda073702d49d3608dd8d90bb03350d4d4854e04d5c25576573173d4277605e2d400b52835858d79239400eb0b4f09556165a06d6858ccd935280d4c03628039c28eb9c5650f5173d5dc76344d9c28ba234e50d5c15 ++
      wordBlock 18 6 0x5a0ad6daa35674e62e2d200b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m1170.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨347,
      wordBlock 18 60 0x57617606e3920330a5d4918b7a239e08eb4c4d8d936764ddc539824f689581b5b1b16d545b593306ecc89b36a9cdd273751cddc7515bd49d35354d82b7624435634e6ce4e54d5d955991966cecc5cf601ed817b6246d9b38b5852d6b4bba43a86d38404f19158405a1033280cca83528039634e78a3ae3157515654d5d54d45cf57512e88cd585 ++
      wordBlock 18 4 0xd435b535c4e5cd5c1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m1170.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨348,
      wordBlock 18 60 0xcc9935246d8c60b6362de08b7a22ea84d48135bc4da1b368ccdb1336c6cdb8436e70e7824d8d939824f4a93da24f6a9581b560cd5d945a469699a5b0b56c445b1916c6ccdac73712cdcab5681d891367122e82cd40d398593813576556646d9b38b5ad2ee90d61635e48ea0b4e10158405a06d6840cca83528039034eb9c35614e60e57055660e ++
      wordBlock 18 10 0xd88b8ba334e0cd5d85cc0cf606ed83b8b4803922330b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m1170.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨349,
      wordBlock 18 60 0x5a40f3264d4918b4c12d8b8b73235304d6d139b28e7024d9d938c25b1116d64cc3bb3266ccb1b36a9cdc4b3732d456f56d1d82b76364d9c48ba0b2ec0cd40d4e0ad5c255991b3133cc58f3173d817b6246d9b38b42d2d400e5003a82d38404f0953c645595958405614168405a161695bccc033364d4c036300390355c54d44ccba2339839660e ++
      wordBlock 18 8 0xd417b50d6d4d70d41d57074e4883ac0d680b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m1170.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨0,
      wordBlock 18 60 0x2aac4c80b320ccc9aa44859135c464a1472a87172241d8909624f1304acc488464412918536aa226091220a759314411860533ca228826e50a425290d4a59d458b91d5c49d85480b520ad49738485a121e84bba2af190aa24cca254a0961626e70ca0b4585927714a1612c2588ac22c2590ac24a0b254409bac328ad161e4597a2c3590a224cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3222.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨1,
      wordBlock 18 60 0x5244ca8a026e10c83344d72241d8909624f1909a094a826e90a5852aa84ab61304ccc4a831400ca1b464412035489812b61505cd47325210148505256d4daa85b5a1c54871b21dac880d62b59900ce427090a0246f229d654cf2534ca1a6c86eb0a42531ea927618487a12a884b5a2af131cc91656471b12c258b0949510258789bac49d664cf2 ++
      wordBlock 18 6 0x44c40c48032609233050cc14903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3222.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨3,
      wordBlock 18 60 0x320ccc98a448b913544a4c224e1893c494a826e90a58d29bc4ab612b694c02b304ccc488312a0c79246441203549d252840500ad427051cc9478a5210212c6852a21c54889c22ac9900ce42709122246f293348c510534ca22888aba49b94290d4cb3349d8528705202d482b84bba2ab18abc64cca31e291656475524a0b933a8ca2b4b0d62c35 ++
      wordBlock 18 6 0x48cc147129090214502aac4c82b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3222.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨7,
      wordBlock 18 60 0x252609b84326a9135c524ce4cc2252a09ba429614a6f12aa64ab592b694c13331220c71246441191846d711c644898128404b695427051cc948405250d4b4b536aa12c686d721c6c876b22260889c226f18aa264280912224daa29a64a759533c94d32869b21bac294c1494b84aa212d68abc62c9d90aa0c50831c291656461409bac49d664cf2 ++
      wordBlock 18 7 0x989848cc12900911a0a8a050c221450⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3222.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1170 : BetaIrreducible3Modes.m1170.Ranked models[3]! BetaPrefixes.p331 110 136 :=
  (((((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8))).append (((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))))).append ((((ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18)))).append (((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))))))

theorem span3222 : BetaIrreducible3Modes.m3222.Ranked models[3]! BetaPrefixes.p331 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29)))


end Seven.GateBits.BetaIrreducible3Rows30
