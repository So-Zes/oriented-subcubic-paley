module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible15Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible15Rows4

def input0 : Chunk := ⟨8,
      wordBlock 15 60 0x585d22ae50ecad5995d333880f10352a0656b0b1a971032206878dd11da23b58807901aa3604c6a9d213a6281e52b2ad315acab635852b5816b1c0ab81eb0a0e1794485891112a6368ca1e959d32ac918931927224e849d4a54a4ab523d12a64819910a6c656b1428685e93355214c883 ++
      wordBlock 15 13 0x11ac303c80a490f13102b545c4d21aa5604e969d8d4ae2c1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible15Modes.m1573.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 15 60 0x2c6a5c40bca990332206468d0f1ba238587654ed1202b42bc891913a23604c6a99d13a4274c508ca5655a62b595856b5816b1c01e806b08d6141c488895318ca50d4a88995332ac980931126329069219481c905920d09191305274690b1221a4464a992078a8297113746a10e11a481a ++
      wordBlock 15 14 0x23441b95374ab59a140c832943b28d660f1035235650b0ad59634⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible15Modes.m1573.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 15 60 0x751b540aa8d5a74b5a36c0ee235c66c5038aa7381e713da0bb46b6a630746152c9d1a42b4a9710ae219ccaba8e7744f68a83a511aa48d49d2a2354ceaa075b46c8d5c63b9a382a708d6303c60b8d8f254e715ce99a40f48d6b4c6f576bd76af31ab774743d6e8ae15ece9cda3ad31ed15 ++
      wordBlock 15 36 0x674b635b2a5b8a9a8e98c69954b5a26d0ada36968d874b48d699b28d694cda07b44dcd5d4f5c6bcce89a4335aba5eb4c0ec68e54cd20ba579b4336a96f44e111c3a3a85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible15Modes.m1573.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 15 60 0xba0d747b04460a8ce97b46b6a630726358c9199d034856910e119c42bba07b2af6b283a50f2a235498293a5306a887541ab795910b8c1718f08d6285c6c792233a66910d235ad31b31b673b48b69976836d16da9db57b6b336746ceada21bcada60b4c56b3ad8d307574c7857b3a76cac ++
      wordBlock 15 29 0x64a8a8c151d6e32e310c6bd8d99921b27264ead232921d262a5e5647b2a636466cc4e231cca39ac750aee56a3154caa9e5546ad21da74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible15Modes.m1573.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 15 60 0xb5e9719ae835d1ec2218a07154e359c6c3b2176a66d5a60e4c6a58d63260690ad6a5c42b8867322ee89ed650f2a1e9446a97a5306aa0d5bcac88591aba218567142e4a9ce219d33488695ad6b36b56d7aecaeda2d6982d315ac8b59d6c6b654ed10a1eb5322e6ae11ecd1cd9c9bc8ed62 ++
      wordBlock 15 33 0x33accab2da36978e94c70e553d7188631ece2d9d2993952f2b23d953348f6959d63cc18183836866f44dea5cca39ac751b4322a3154caa9e5540aa8d5ad1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible15Modes.m1573.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 15 60 0x710ae655d313a887740f6b283a50f2a233446a9305274a60d533aa81d506ade5640ec88591ab8c17442e88e0acc2358567181e485ca919c433a46903d235ad65b55da65b4ebb45b68f36746ceada21b463795b4c16b3ad8d5b1ed953b2af6886d11dac6c1d5d465075b8c582af388b672 ++
      wordBlock 15 24 0x64eb647b255e4ac7118e651cd65462a99553caa815b11c6238d671b0e763d918c2a592332746740d215a54b846⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible15Modes.m1573.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 15 60 0xb6076c46e676148c2c18c471ace361ce27b5698d4b1ac650cd215ad4b885710ce645d443a8e7744f689ed650f2a2334bd2a6654ceade56442e88e159c2b58a17181e362c95395233a4674cd221a56b5a636836d176b56d7aec866d11b2af688ed60dac743d6e6ae286c6c19a39bc8db19 ++
      wordBlock 15 27 0xceb2c8c635a6b44d6a9b42e95c7110e2add45b3a2690d5bd2b7ae4ab6110da19bd137a97328e6b1d42d110a231532aa795af4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible15Modes.m1573.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 15 60 0xc6238d671b0e6abce079d8f682b0746152c91993a34886952e119d443ba27b4541d288cd11aa48d49d2a235711b221646ae31dd10ba23846b0ace303c60b8d8f282e548ce219c57481e91ad699ad65b39b68b6f476c16d8aed4edabcd9d2d8d6ca9d957b5818d5bba3aa0b74573a75b19 ++
      wordBlock 15 30 0x2a39e4a86b454c0698cb8887356ea2f1b333a26b576446c8ce4abca99953b482e9596c8ce111c3a3ba5a221540aa8d5a74b623711b0a46160⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible15Modes.m1573.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 15 54 0x8d7215d811d03ce359178e2f526e64dd0a6714e949d893b9294358d8b5556ad42c695072a66571cccc99a933b098f1334270c4e99234a54d9135230c88f191a3a2a765503aa27454c702ae254c68e2a0a56a4bc8a84352b4b58a14342f495984c19222c883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible15Modes.m1577.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 15 60 0x222a46b8ed5215d42eb027a05740eb81e712a236b15882b505c38bc717962f446c71331285a50e4a5214a82c6c5a98b5556b2c2a085590b1a571caf49945333266a131026684e192a2c8829111226a461911e3a2a7689130227446c0a98e244468e2a0a99c9421ac62959932b09832548 ++
      wordBlock 15 1 0x2558⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible15Modes.m1577.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 15 60 0x233c8179530c08e813d02ba05a95012a325620b99178e374299193a527514ec4a1414392c4558aab1b16ad42a085592b4657a4cd499c44c1099a138648c091a523aa5599105222244d191a33207654ed11dac40ea898113a2b59891112a63791711363299c96312d62850d2b326562445 ++
      wordBlock 15 5 0x206546b8a5096aa42c4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible15Modes.m1577.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 15 52 0x46bd0338bd49a235056a50d60aac2a5aab2a2e57a4c85995533b09c313a6486a95152a6a5599065230e469902b206a46acc0d191a3a2a76b1015a03542bcad655b1c02b81eb121631946d12a0a56a4b19179137469d3940d2d629599335640d4883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible15Modes.m1577.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨8,
      wordBlock 15 55 0x8d791ba2b5c8dac5838bcb260e5286b0a96a62d5595c72bd26514cd499c44878910130426204e189d624084a8a958240848329111226a461c8c891e440788d5981a32207454ed6201e42bcad315b1c01e8c651a38a829632374698ca14342f4959932b12a4481a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible15Modes.m1577.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨9,
      wordBlock 15 52 0x233c46b90baa23046e918c6378963137429845318a95052b0b5316aaad658559288e551cae324404c109881334270c4e992042545903120ae46199103a2a7655015a15e5432ad6607ac429890b1b44a8295a92f2268665464cac99aa90a52a44883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible15Modes.m1577.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨10,
      wordBlock 15 53 0x48f0405c88815b095012b0a5cc8dd0a60e4ec4a0416152d555ab5087a15642e0953330aa651121e26084cd09c32408485095152a6a559902120ca4414888913523c880f181a3b2a85795a62b59803d03d6254c6d12b5258c8b88a6324e9cb58a546481a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible15Modes.m1577.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨11,
      wordBlock 15 58 0x16a2ad4a5a9a44d48d19913335685751102b4b2e645e8930726114e94a0ad4a1ac155854b556565cad1995448789101230481090d52a2a54d9021226a455c8c391e440ac81a91ab3034640ce8a9da2406aa86600f40f589531b44a1495052c6468653192d62850d3355214c81a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible15Modes.m1577.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨12,
      wordBlock 15 53 0x119e46e90338a0415012c625cc8bc717964ea29dc940c282b5286b5316ad428485a12b46571cca299a8488099a1386274c4eb120424194ab32042415c89a9157230e46411ab3b5880ad0af2a19805702ae214c6ce2e226864dd1ad6285e92a31214c8d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible15Modes.m1577.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨13,
      wordBlock 15 55 0x4c613b12943582ab0a96a642a085590ad2511caa395972b8e60acc85991932889821310266890d52a2a5609135230e469c8f2206a46acc0d191032347655015a03546c0ad315acab63805702ae07ac485891118c8a8296322e226c64dd1a81a951932b12a44883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible15Modes.m1577.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 15 50 0xa10979637189d896ad4a2395172a8e60acc85994532a899a1386274c9065234a54d4ab3226a4559035223c46acc81991a38587454ed6202b406a81d50af2234448cad655b1c01e805700d621495055858b58a11a4a19246890a5222c883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible15Modes.m1577.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 15 53 0x2468913122a10aec4a82e645e8962aac658509287260acc22990b3230910131e26684e189c813ac4810918123ac810911044788d5990338587654ed1201e405681d511a2274569900ae01ac4882c646e8d319281a585908d25464cac260c4e81222a548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible15Modes.m1577.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 15 54 0x89a9da52c626c71328a67158aab1961424c1599184c109881334481090d5234a5454ac1204240c482b91104078815903532206640e161d153b2a76b1015a03542bc89191b02b63803d00ae214c488285268653a72843585908d250cca8c995848d09d02429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible15Modes.m1577.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 15 49 0x44088d1454056152c5585090ab260acca224404c7899a138627209021234a4754a9a956640848329105226880f111e32206468ed1203540ea85791232b4c803d00d6214c4a98c6450a4b19171134329d3940d2d6294332a309d02445⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible15Modes.m1577.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 15 50 0x10aec68a36069d896aac23094472a2e551cc1a98553216651122026204e19220a4694ab29582408483291564078815911e32347454ed1201e4056898150caa63803d00ae055c42928525414b191a195086b58a50c9306274090a52a44883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible15Modes.m1577.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 15 52 0x8d151aa635915192c625cc8bc7276250a0a542511ca9999193288910131e26684e189d3240848329105230246990212062441489a203c44788d59903323470b0ed6201e44c0ad3200f402b88525c44d0c9ba35858b58a11a4a19951932b09832548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible15Modes.m1577.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨27,
      wordBlock 15 48 0x803a5cc8dc627624ee4b5316ad428494392a66551cc15990b3288982133427204eb1204242848ea95652b048109031226a455903532206468ecaa03540eaad8e055c4882a0a5c44d8cac2c5ac508d25461234274091152a44883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible15Modes.m1577.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨49,
      wordBlock 15 52 0x6d45694768638ab772351d6e66631ecec4d945b4336b26f536966d71daf4b6196c736516d05da59b5699233274650cd115a42b4a97b2b491a93a5306ad9d610ec81d91ac90b92a7282e883d207a46b5b1b07574c7447ae8ae0abcd1cde46d666d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible15Modes.m1577.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨50,
      wordBlock 15 60 0xc950e169c3938887134e669d21ba74a8c171b2e6a5d05c5698c4318f67166d64de39bcb37a2b48769d2d71db0cb639b28b6966d4cdaabb59593a33a0690ad221e563da2a48d498293a56ceb2076443242e488ca0ba40f488384374c6ea3288f5505b8c5847b1b036726d1d698ed666d15 ++
      wordBlock 15 3 0x164aed79b588⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible15Modes.m1577.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨52,
      wordBlock 15 59 0xce7b481384270b55182a3ad529b8d973b2e8a5d1ac16b8ad33a567626d0cdac9bc737a26f536966d68daf4d90bb45368d6d2cda99b5699303274650cce81a42b4886952f6569235260a4e95b46b79591ac90b9223254e91a7320ea3283ad445c50d9a3b388b6726f236c676566d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible15Modes.m1577.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨56,
      wordBlock 15 60 0xcec2ce199d652c6cab2c679c55b9937516ee6688ad11da2575336a74d4f5b999738ae765d05c23b853b0bae346c6bd8d9b1ba66b2ce659d89b45378e6f44dea6d68dae3b5e96c0f6516caada0bb46b6aab4856b52f6b2b68d903b2359217481e91ad6b2c2adc41d505c2bcde46d666d62 ++
      wordBlock 15 5 0x339ea5a94b5b2bab1a6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible15Modes.m1577.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨57,
      wordBlock 15 60 0xa62163cb2546948d2b1ad7184f319e6346e209c44389a7306e64dcd5bb8ca26b7352e715d05c15d853b0bae2acc5698c1319a635ec6e8da19b593796b5c76bd2d8e6ca2da0bb4b36a634856910f2b2b7958d0b22192172446910d6c6c6add4654c8aa0b74570af6286c6c0da3ad666d15 ++
      wordBlock 15 7 0x14c634a5b8aa6d556bcda5452d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible15Modes.m1577.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

theorem span1573 : AlphaIrreducible15Modes.m1573.Ranked models[1]! AlphaPrefixes.p31 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7))))

theorem span1577 : AlphaIrreducible15Modes.m1577.Ranked models[1]! AlphaPrefixes.p32 0 22 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15))).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18))))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible15Rows4
