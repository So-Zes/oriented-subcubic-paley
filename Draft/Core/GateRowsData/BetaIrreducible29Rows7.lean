module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows7

def input0 : Chunk := ⟨144,
      wordBlock 18 60 0x32a25427631a20ca88250b495ad2686cada532a2ccdaa46069195b48d81281b4b6954270519d94b4b536ab115bc52a316d6c65632270d09c34672d1a2746f2d1d274a8b25e4c9d16284611cd6485614070c5c4f2b1d25c409b1826c78c5ab499c129594b1814670c8564ab19318c91958c447b1716c847723602ac74aba5310a9474bc8463468b ++
      wordBlock 18 1 0x123a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m3004.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨145,
      wordBlock 18 60 0xc89d32676d01d8cc2b499d344ab25e489a1b276b0a6362ae90ca8b4606d195b48d812d64501cd467651bc9474ec446f14a8c64631958c6d732b19d12a34749d2a2c9118266509c2e48d852c66c5c4c942c250b895ac25c40979426c60ab18310ad195e4a5672119c8564aba146561474ac8d83474a316a8c633465711c2e519cf2118d02a3468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m3004.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨146,
      wordBlock 18 60 0xd1524ca88336a0cdab489d54675536a32670d08cb468dd2d28942d266409dac2ae8ccdaa465691990489c12d64500cd427051d254c2d536ab111bc5c4b211bc8d934033d02b74270d12a34749246a0c1a8463512361c5c4f195ccac749790298d4c5ab499d5281d4b58546702ae852c65c8477474a2ac74aba5310a8c633465714633c42a340a8 ++
      wordBlock 18 3 0x123a3c52b744ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m3004.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨147,
      wordBlock 18 60 0x31a20ca88336a3191e276b0ada532a2ccb4b4656d23604b191427052d2f14a8c5b5b1712c65632270ca4632958d02b74270d0bc34548d19cb4689d1bcb4b4b26650c4ca31a2d1994473591d164856123614b199407025c40979026c609b1e499d52d604b5854670c42b321192ac651958c447b1716c8d8340ab2ae95474bc45632118d1a2f474b ++
      wordBlock 18 1 0x14276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m3004.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨148,
      wordBlock 18 59 0x11794c52bb44ab298d8ca8b336a9195a4656d2360498d9295b51bc94b4b536ab102ec52a31958c83d740add12a34689d1a3b4a8b270b8c68b4635123614a8771713250b8971025e509a1e26c60a6352ac61181e498d528194a07529594b5831710c8464a63146561263151d2b10aec8d8340abd1d28aa1d316a9195c51d2f2118c8d8740a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m3004.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨149,
      wordBlock 18 59 0xcdadc99d89a1a318d4cdab45e53467026d709dac2b694cdaa46069195a489c126764a06d4270536ab16d6c6d732364d09c34672d1d24911825e4ca118463511cd647459207048d854070c5c4f40f0256b0971026c60c5ab499c1281d4a5652c604b5854670530af17102ae84c632519cb111ec5c5b211dd1d28aba5318cd195cc44632118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m3004.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨150,
      wordBlock 18 53 0x14276c99db4676499d344ab2b694ca8b4656d236051d394c2d536ab14a8c5c4b1958c6d73468925e4c9c2e2846123614b19b1713cac74942e25c409a1e26c60ab18316ad181e4657926354a07529594b58717102ac64c632465611c2c518cb115ec84772360d02acaba5310a8c633465714673c846340a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m3004.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨151,
      wordBlock 18 57 0x314add19d8cda8c52b32670c99d4ada5336a9195b489c1281b509c146f252d2d4daac456f2075c857b2364d00cf4073d09c344a8d1d27474ed2d2c981c270b923614b59b454ad19cc942c250b8979025e509a1e2ae80c42b465792670499d52959316a11c2c4b195474ac457b474a2ae94c5aa318cd181c465711c2e51d2f40a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m3004.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨152,
      wordBlock 18 60 0xd12b4cda845e512275519d54da8c52b314aec88d496d625e48aba32b694c429460691990498d94270530b54daac40bb111bc5c4b2270d00cf4270d12a34689d1a3891a825c4c9994270b8c1a8466514070c8bc72b1d250b8979026878aba0310acc5ab4607926754a065281d519c14c2bc42b0a631318cb10aec8474ab1d2ae954633c42a340a8 ++
      wordBlock 18 4 0x48e8d19924664f44a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m3004.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨153,
      wordBlock 18 58 0xc52b4ca8d499d1295ec52b89a1b270b0a636463412270499d9295b509c1474ec5c4b20f5d01cf40add09c34672d1a249118270b8c4ca488c52d66c657322f1d03c34673250b0942e25c409a1e26c609b1e298d4ab1846079195e498d526704a0752c60519c14c2bc5c40aa19498c54672c4478aa1d318cd195c519cf1118c8463474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m3004.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨196,
      wordBlock 18 53 0xd99339234e81a3a86ceb1b4cd993daa540cd5234558d956765644d62448c2ba3c2d8f2b6528695206601d9891264cd9a86e6ac99ad70bba559d2e342a97358bba259d323ca9948ce5cd12d0a4d63139414ea1c4f0a956315a06a32868f0aa52349a870b50235c4cd7933a8753d66558cd58445a5723c2e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m3004.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨197,
      wordBlock 18 60 0x3a06d571299320d484548cd615c8d0b8b5a8340ccdd9439234e6ca3a468ea1b4cd993902540cd5234559c956765765168435a46a302e8ca023c2c8f18a3cad940ce52f09891262809923666ca9a86cbba536650ea8d59d2e5cd699328b5063ac69563459d30ea1c4e1095843948d2528498a126a1c9aa30d633394093d66558cd58445a5723c2e ++
      wordBlock 18 2 0x35200d990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m3004.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨199,
      wordBlock 18 54 0x2e21969183a075336295bd0d481358d8eb5c4e4093b614f0b556365765168408c0ba34298f0b63d6294bc25d949807664cd36650eacd4cd85523156351599499328b5062ee88d7943ac69384659d31681d97344b4292ee84d6314f589563159d2a328694bd0b5aa39408ea1d4f0b9695c8f0ba528194bc66acd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m3004.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨203,
      wordBlock 18 60 0x4f5815d1359d223a6697342668d9ab20b4a92d6a0b5ad35400dd9439400e6ca3aa30eb1b4e1013b61559d957115644d5d9458911695b8ca023b618f2b6527494bc252f69734a5d94989126280992366a8b2ee94d9943aa35336155c4d674b8f19a5cd699328b5063540cd7943ac6938464f58556745a1163ca994a0cd5014f189684235c4e5281 ++
      wordBlock 18 14 0x36640ea893aa2d336055c4957169890264c83a21153018d108d48335e413906⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m3004.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨204,
      wordBlock 18 53 0xea8b36644e81d8d0ba56f435204d6363ac6d3b614f0b556365644d601d5a562302e8ca0234298f0b63d628f6aa5d9499334d99439328eacd4cd85523155c4d58d456651674b99328b42e2ee88d5034f585674c94a0e5cd19ab28b5a92ee84d7914f589563194bd0b5aa3a875695c8f0ba3cae94bc66acd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m3004.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨206,
      wordBlock 18 58 0x9510e54448d0b8b5ad35204d6363664cea1b3ac6d5033558d9567655c4559135807567495a562302e8ca023b618f0b23c2d948da52809891262809a86e6b5c2ee94e81c4cd85674b8d0aa3d66358d0eb1a558d1681d948ccb50135404d7113a8713c2a5610d681a8f0aa52349a870b5aa35e4ce5023a8753d66558ce3c2e94a066a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m3004.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨210,
      wordBlock 18 54 0x5a86deb5b5a869d443751113c2d4f1915676741d9e8437ad72b0aeb43dad481b846ee24459d2d6a1d6d6a9bba574a06d2f1b5c4edcd64e11956745a075b0a96c6a9b8466e205b8866ee89d07476205e885ad11ad074b43c6d444b540edcd1b744ee11ab91113c2a558c5d073b8476e5054f199563376111e844⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m3004.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨211,
      wordBlock 18 56 0xb9a316a1b573593c60559c13c64559c9567659b296a1c6c6b5d27476641dd9478a11e44579235e8437a201eb5cad402bc65b41dad0f6b7652e244b9b29674b6c6a1bba5741c1e442b43c2d673b735ae1184e11956345a115b8466e989ba66741d2d074b84693c625a109d8437aa32bc62b91153c664f599563376652b502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m3004.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨212,
      wordBlock 18 59 0x16a1975101eb5b4e9955cd6540c566cd6ee81d4444f1913c65558d9695b6c6b5b8406ed85bba476641dd9478911e4457a102b0aead116b500b43dad500b5bc6d913b7652e11bb910152315a875b1a86ee95d07074a06b301af0bad070b5c4ee1184f0a5681d6e219d07476206d074b43c6d503b7346e444558c5b0aead4053c2e76651e844⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m3004.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨213,
      wordBlock 18 60 0x7511ae68dac2b6d712b5c593a6655bd156765735166ca5a101b5a976101dd9478075e8407ad72b0aead2a6b500ad6a6d076b4bd2d500b9236e4c8b9b2933615635159945a875b3a16d6a9d07074a05e442b41c2d2f1b745ae1184e1193c2959d31b1a96e219ba626e999d881b43c6dcd14f189563159d29b8426ee85e842b93353c2e76652b442⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m3004.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨214,
      wordBlock 18 58 0x5734166c87ad6d3a665a869b4464e1013c2d559d9571159b29bb61741d9d8407a101e883ad102b505b41dad0f6b5102d711b644ee01db846ee4c84cd85674b5a875b0a86d6a9bba5741c1d28179109ea1db41c2d713b745ae1184e1193d615a075b0a96c6a9b8466e205ba62b744ee11a4e1093c2a5a06ab501b94153c66558cebc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m3004.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨215,
      wordBlock 18 56 0x5ab295cd25a86deb5b795293a667510dd4447ad6ae1194cd995cd45765166ca5a871b5a9749d1e95ab41dad2f4b5c46e11bb9401336159d2db0a874a05e81cacc06d2f1b5c4ee1184f585b1a96e119b8816e999bba276646b446b41d2d0f1b540edd11b744ee4444f58958435a569bba1741cdd883b54053c66558cd6844⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m3004.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨216,
      wordBlock 18 57 0x16acc795296a1ab59d13c6555e455cd459b29b1ad77651e24479115e8407a469eb5cad102b505b4bd2d913b846ee244b9102e6ca4cd856a1d6c2a1b5aa6ee95d070b41c2d2f1b5c4d3d61559d1674c5a115b1a96ee89d07476646d074b43c6d0f4b5112d503b744ee11ab91113c2a4f589674a7664ee11d558cd58445a111d994⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m3004.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨217,
      wordBlock 18 55 0x13a60573413a644e9955cd64e99956704f191571159b29bba4741d9d99079115e48d7a102bc65b41dad0f6b644ee11bb9321336155c4d674b6c6a1b4426ee95d0707910ad0f0b4c06d713b735ae1184e1193d61559d168456e119b8816e999e885ad41ad074b540ee11ab91113c625a10ab501af18ae4454f199d994⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m3004.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨218,
      wordBlock 18 59 0x1e54b6ed81eb5b57359e54a4f58156f45744d66cd4f0b5563655e455cd45807566ca6d6a5d88077651eb5cac2bab500b43dad500b5c46d913b846ee5004cd85571356351599459d2d6a1d6c2a1b5aa74a05e95caf0babcaeb5c4ee1184f0a5681d6c6a5b1aa6e205bba276645e885b43c6d503b744d56316ee86b501b54053c2e76651ea8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m3004.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨219,
      wordBlock 18 53 0x1d446b5c49eb5a559d956f15735166ca76101dd947a069e840ad402d076b644ee11bb94013361566516a1d6ce85b4426ee95d07079109e95c7a876d070b4bc6d713b745938464f585674c5a075b1a96c6a9b8466e999bba276646b446b43d2e11ab93313c624f589695a6ee85d993b84753c66558cee502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m3004.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨220,
      wordBlock 18 51 0x16a1b7ad6d6a1a7510dd4444f0b53c64558c9567655c456a1c741d9e01d7a10deb5cb41dad274b846ee2444cd85674b5a875b5aa6ee95d2817a876d301b59cee1184e119681d6c2a5b1aa6e119b8816ee89d074ad11ad074b7446e11a4f0a9681a741cdd883ad406e5054f199563376111e844⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m3004.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨221,
      wordBlock 18 59 0x16acab9a32e68d573496a1bac2b5e54aac2a1d44455bc55cd45765166ca5a871d27479115e48d7a202b02ead102bc65b41dae4404cd85b5aa6e995d070ad6aad070b4bc6d6734e1193d61558d168456c6a5b1aa6e119ba666ee89d07476645e885b43c6d0f4b9112e4cc59d29695a6ee86e4454f1993d66558cd68445a571d9947aa36bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m3004.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨222,
      wordBlock 18 53 0x16a1b751016a1a75111e4444f1913c65558d962446c6b5bba476641dd9478911e4457a102b0aeb43dad481b644ee11bb9102e91a548c56a1d6d6a9bba5741c2bc2eaf2bad2f1b5c4edcd6559d1b0a96c6a9b8866ee89d0747a216d074b5112d503b84693c2a558c5b0aeb84753c2e558cd684476652e502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m3004.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨223,
      wordBlock 18 53 0x1eb5b57359b4464f0b53c6459b29b840741d9d8407a10deb5cac2bab500b43dad481b9321674b5a875d07074a05e4427a072d2f1b59cedd16b84613c29559d1b0a96e119b8816e989ba66741d1e885ad41ad074b43c6d444b846ae4444f18956315610d68426c2b93c664f599563376111ea8dad40abc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m3004.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3004 : BetaIrreducible29Modes.m3004.Ranked models[3]! BetaPrefixes.p331 58 88 :=
  (((((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows7
