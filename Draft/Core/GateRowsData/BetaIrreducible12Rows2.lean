module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows2

def input0 : Chunk := ⟨146,
      wordBlock 18 60 0x2ae71299d51dc54c13531414d53c4a8094a825400971225e48a5ad2ae90c488312a0c7924656d1c2b47181267449bc52d644b695495bc4a031364c5c4b215bc8c034270d1b2b46f2d1d24a4054a0152d6951ec94803c45af1320314a0c73232e291c54471b11d5449dc54c68c827722a0c8ad72330d04ab42b0d0cc12c604b584c7b2c8c83416b ++
      wordBlock 18 11 0x96d226e88c6f14734946c9c498316d2d1b27469129034a508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m1074.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨147,
      wordBlock 18 60 0x2aa80c6b05204f2708252a097922686ca42d298d8aa1b31c40ca884656d2da55256f1364c5b5b2235c8d932688d19c3471025a409b20315ad18de4992128d951ecb1320d19234690254a0c52b31cc0c73231e28ca0b32c2d1816461611c50471511c68471b11d544b0954c68c8a9722b5c9cc3470a256b0ab18310ad4670d1a20c7b2519232320 ++
      wordBlock 18 4 0xc489b126629034aa98⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m1074.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨148,
      wordBlock 18 60 0xd1a44a60d29e34aa982aa80ab9c51dc548135254f106ec43bb1656d1ac74771252a09792318d8ca8845b59281b4b1912d64c5c4b268dd02b74689d1b2b46f22501897b426c80a4053100d27b54a365464e51ec94d69c437b1695c83649528314acc7323282ccb0a32c2d1850461611c6c49dc52858c8274942e2ac61263529ed4ab2031ec91d6c ++
      wordBlock 18 6 0x26e88c6f1476a92da451bc746c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m1074.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨149,
      wordBlock 18 60 0xc48989ba229a211daac4998ab9c31ac147715304f12a0c9c20979231a20c710463591dac4a4612d644b69716d6c89832670c9a232689d02b74280d1c40969029ed0aad94992128054b5a71320d1a40961632c28cb8a46059185646161185e4a1631754c827726b1c9dc74173d1cc097104607926704a0754c2bd1a20c7b2475b14648535af416b ++
      wordBlock 18 1 0x310ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m1074.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨150,
      wordBlock 18 60 0x2500d18da26898aa262aa60aaa02aa84aae1328391c134754d48505304d4d53c41b310eec8dd340b5d03a894a826e90aa1e2ad84aba4312a0ca884607519104656d2c2d4b69548405256d4daac40bb215bc857340add0c0c9ade26c80c403475ad2805c437b2323254a0ca0b32c2118584a1612c25c827720b5d04cb4333d0dccc42b4a074ab20 ++
      wordBlock 18 14 0x476889aa026b98ab8c4a617133332b251cd2476491daa4b6b71266c4bdb2264⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m1074.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨151,
      wordBlock 18 60 0x2ae71277453143105ec41bb10eec4a8094a825c4897922ae90c488312a0c7923286d1c6049bc52c2d4b5912da551d254c2dc40bb111bc4a031300c5c4b215bc85732300c9bc72749d09c34303d1d249ade29ed0aad951ecb10dec4c80952831cc8ca0b32c2ccb8a471511c6c475512c25531a322a0c8ad7412bd0ac34333d0dcf470a25e532320 ++
      wordBlock 18 7 0xc6f14734b46c949933469129034a508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m1074.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨152,
      wordBlock 18 60 0xd1a44a50829834a78d4a67547715304d4c505354f12a0c595894a825b589795310b4c488312a0c635459d91c6049d252da5518d946765256f111ac8d93268dd09c3468dd1d24940631ed527b54a01710dec45af1320c5a5720d9254a09616314a11616471411c54471b14c68c82772330c9ad72771d04ab4330250b9281d4b1832159475b32320 ++
      wordBlock 18 4 0x47688c6f151b2746c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m1074.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨153,
      wordBlock 18 60 0x29e34ab9c51dc7106ec4a8095ad26c6ca5ad2ae90c6883286ccb1b46359463551d254840c4d9316d6c85732260c8d93268dd0a03468d25a409ade2ac8d18de4992147b2c4c83469025858c70a31cc0c73231e28ca0b4605918564a163209dc8a8326b5c9cc3412bd0dcf4708d1cc34732250b89710298d52670c8567468831ec94648c8c83416b ++
      wordBlock 18 3 0x128de253b8a60d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m1074.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨196,
      wordBlock 18 60 0x94b1a534494e125d539b3a8b4812d2a4d48135b44d6f136c6ce4853ac6ceba44d8d936764e4093da24f6a95636559d9590359d2569025a469695b5b0b632368cbda3a668f0b63cad8f34a5244949d25a1b989126a1b9ad326b5c9b2b4b56935a44db234d9393d225a36a53b49a9326c952e898e58539834e78d55d4559435704d5d538cb1a3ce2 ++
      wordBlock 18 13 0xb5412d614bae636e30db9c3ac2d377155959678d5a30969435a60a3ca5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m1074.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨197,
      wordBlock 18 60 0x94d125d5498d10b5ad2de48d71035c48db1b4d8d936764e4093c2d4f1915636559d958465759166ca5a409691a5b1916d648c8da32858cbda33a28e99a3ace8f2a23cad949d252f294bda5a1b989126a1b9ad326c2d9b2b4db234d9393d6c56019664897240ba2635610e40d39614e70a39e28eb8c571515d548cb8a62c23901538069480e6205 ++
      wordBlock 18 14 0x35bca3da59ad2cb5852eb98d73236e71381659e2969825b0956c6c8f29652b0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m1074.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨199,
      wordBlock 18 60 0x35b58b5852eb84d61636e71581659855678d5a60a52c6975526cea2d204e42d3ad7136364d9d93902558d95840561196d6494a0252f696b2662809ad7157b4560196d6c9481a5ad939614e60d3ac28eb8a3ae30eb9a3ae715771571515d545983632268cb1a3ca18f3863ce998b08d7943ac693d618f2a65cd12ec88e4054e019664c972466ada ++
      wordBlock 18 3 0xd4c65b4aa5a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m1074.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨203,
      wordBlock 18 60 0x2ed84d71236c6ce5003ac6d36364d9d93c6456345591359b29691a5a56d6c645b59232668ca1633a28ed863cad948da5244949d252f69686e5a8996b2662449aa226a899b0b66cad2dec8bb2036c8d364e4f5b25ad9972426c9535610e40d39610e58539c28e78a4e50558135650d5953571515d548c89a32c28eb8662c23500ce4054e01a6205 ++
      wordBlock 18 11 0x158d68f6966b4b2d614bae159e29698294d125d542d6b4b712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m1074.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨204,
      wordBlock 18 60 0x969726b4b2d318b5852eb85377159e35694397550b4812d8d8db1b390b4eaca4d8d936765a101695b5b1923cd18f6aa5a1b96b266b5c4d93968035b5b23d6996b64e5853ac28eb8a3ae31394155dd15813565055943571515d5157551660d8f2863ce18f38a3cea2d0b8d50335e50eb1a559d26aca2d018bb223500cd7b4390155803599325c91 ++
      wordBlock 18 1 0x16d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible12Modes.m1074.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨206,
      wordBlock 18 60 0x9aa666c259b2966cea2d204b4a92ed84d48136c6cdba439400e5033ac6ceb4c3ae9138404f0b53daa5744d68405a40969595a56d6c2d8c8da32468cbda3a668ed863c2d8f34a3da294912527494bda5a8996b265cd2989126a889aa266ac99b0b66cad9b348b5694f48a53b49a9326c952e898eb8c3ae7139415650559435754e32c69704cd503 ++
      wordBlock 18 21 0xe52b4f6966b4b5b5acb4c12d4a0bae13682cdb8c36e70ea0b3ac2d39515a309698594b1a534494e125a0b9754e6a0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible12Modes.m1074.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨210,
      wordBlock 18 60 0x5a50db9856e899db9cb9636ed2a4d8d937495a4096c2d6e215bba4740cddba4782b5e1ad7a40ab0f6ad206d11bb511ad481b5326dcd2b9326ed124f489b1696c6c9d80376931e805b46d2dd23bb48957515650d5c135754d660d6c1b9d0b17a275e9827a615e99d7a971eb8cad1babce2af3aabd2ab8171ba66741d2b4465600dea4caf48ae0da ++
      wordBlock 18 8 0x7ad2ebda55b5adb1b5b437937715595968c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible12Modes.m1074.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨211,
      wordBlock 18 60 0x5b055d85076e72d584b963539024f0b53d64558d956705759166ca5a4696c2d5b591b0766e201b9926ee91d84676201d9927a201e9027ad31eba4ac1dab0f6af192d0f6b446ed440b5402dd94b846ee485b9235364e5601968da5b5b1b80676241da4caf482d1b4b5132e405571515d546c1b9e9827a971eb8cac3bad1336e9993806746d2e44c ++
      wordBlock 18 20 0x785ad5732ad616e12b4f69559125a401db637ad2eb485af696ecadbb6b13d207601ad0de56059670a59e2968c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible12Modes.m1074.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨212,
      wordBlock 18 60 0x59e3569437604dea99b8676e58d4d8d93c2d4f591581b59d25695b5b0b56d646c0b9b1ad6e981d07676101e0ad786b5e880ac1dab500af192d076b7442dd94b9216e48db9326e503bb1916d6c6c5a5d8037a922bd20b4366d44cb8365394155dc55943571515d5459835baa178275e19dad1bab4c1ad3a6dc546c2a5b881ad119580376246e44c ++
      wordBlock 18 13 0x13c544f6955da45a40d6da45b6b1db1b7ad2ebda56c6d6d0de4ddc53c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible12Modes.m1074.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨213,
      wordBlock 18 60 0xb4379581659c29da5c76e72d4c6bb3aaed2a4d8d95d9459b2969026c6b5b88076101dba478075e1ad7a101e902ac1dad446b5206dd94b8076e485b9236ec64bb4493d2255931b80676241da4cb4366e405bb4895774575455d5459835b06e6ea85e09d7a609eb8a7ae69eb9cad1bab4c1af386bce9af4aadc544f586dcd14e0193d6959932bd22 ++
      wordBlock 18 5 0x2b58556079e02d6c6d5d806⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible12Modes.m1074.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨214,
      wordBlock 18 60 0x7615ae50bbb3aaed2a4d8d93676559c156765606d58465758d66ca5a46969596c6b5ba60740cdda89782b5e1ad7a655ea89ad2a6bd12b43cad11bb5102dcd2b744ae440bb349364e4f489b8066e245d1b27600de8057a922e448bb4893941565455c135754dbaa17a609e99a7a676b4c1ad3a6bce2af4a9681d6c6aad503b744d6805af48ae0da ++
      wordBlock 18 12 0x6c0d5585e6c2d558d6af6956d6b6c6d53c2556159670a59e29b985⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible12Modes.m1074.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨215,
      wordBlock 18 60 0x4ddc5670a5a50dba2676e72d05cb942eeceabb4a966ca5a06db0766e101e840ac1dad11bb5326dd94b846ee440b9402ecd2bb4493d225a00d6d6c6e245d803b46d1394155dc557745604d59415650d5c54575455d546ea85eb8a7ae72b06ead306bce1af38abce9af3aabd2ab44cedc544f585b8816e99ad5035600d664c746d1d8917a932bd22 ++
      wordBlock 18 6 0x7a82d3d926c0d9eb4bac0d9e803⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible12Modes.m1074.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨216,
      wordBlock 18 60 0x6c2d6bda55b5adb1b56e01537715a50db98576e72d584bb3aaed2a59b2969026c2b5e0ad7a40ab0f2ad402bc60b446edd94b940138054f489b1b27600dda4c7a016dc91bb48957715650d5c13571515d5357551baa17a275e9857a971eb8a7ae31eb9a7ae72bce1af38abce9af3aad1334f585567459d31681d6c6aad444b911158035a016e44c ++
      wordBlock 18 2 0x6c0d6b1b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible12Modes.m1074.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨217,
      wordBlock 18 60 0x5a50db8567604dea587aa62e50bb963536364d9d93c2d558d95670559d9581b563455c645759166ca5a06d69025a4696c2d5b1916d646e649bb6176119d99276a25ea89ad2a6bc60af192dc64b7442dd94b9216e5034d93968da5b5b1b8067600ebd20b513139415604d595357151baa17a609e99aad306b4e9b5305b846b540d380676246e44c ++
      wordBlock 18 14 0x5617ab5854dbd958d676c6deb4baf696ecadbb6b557b27a00edd204f095678a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible12Modes.m1074.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨218,
      wordBlock 18 60 0x59c29694376971db9cb942eeceabb4a936365606d66ca6c1d9b1ad6e101d8407644ddba4782b5e1adac3dad446b7192dd94b9216e500bb192ed124f489564c5a00d6d6c6e245d80376932b406b4366ed2255dd15813571515d5157551660d6c1b9baa178275eb8a7ae69eb9cad1babce1af38abce9af3aad4c14f585b881ad11ad50359931ea4c ++
      wordBlock 18 5 0x2b5854f649b1b5b43793656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible12Modes.m1074.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨219,
      wordBlock 18 60 0x6e615db9cbb3aaed2a4d8d936765606d66ca5a409b88576a25e0ad786b5e902ac3cabca9af44ad11bb7652ec644f489d80376241da4c7a016dd23bb489577155dd159435704d5c545754d5d546e609baa17a609e9857a971eb8a7ae69eb9caf386bce9af3aad133b71513d61559d1674c5a075b1aa6e119bba2b84693806599316805af48ae0da ++
      wordBlock 18 6 0x6c0d5585e6c2d56d6b6c6d56943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible12Modes.m1074.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨220,
      wordBlock 18 60 0xb437968c25a50db98576e72d05cb942eeceabb4a95d635a409b0766ed85d033782b5e1adac3dad440b5326dcd2b9102e4c9b9402ed124e0153d226c6c9b8917600dda4c7a016d1b4565055943565455c135754db9827a275e9827a675eb8cac1bab4c1af38ad1335a075b1aa6e205ba66741d1e885b41d2dd13b846958035a015ea4caf48ae0da ++
      wordBlock 18 4 0xaf696eda55b5adb1b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible12Modes.m1074.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨221,
      wordBlock 18 60 0x59c296c155b095ba2676971db9c7ac2ad584bb3aaed2a4f0b5574959b296c2d5b591b02e6c1d9d03376e91eb1aac1dab0f6ad102b500af44ad0f6b446ed500b7652e485b9236e5004f4896d6c76932d1b4b7246e405bb4895c54575455d546ea85ea5c7ae29eb8c7ae69eb9cac1babce1af3a6bceab71513d616e999d074b5112dcd1b9112e44c ++
      wordBlock 18 16 0x785ad6d2aad6153d926c0d9da1b7a86deb4bad216ecad4decab405b43793c254f4a95c50⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible12Modes.m1074.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨222,
      wordBlock 18 60 0x5a3096943b5612e58dbb3aaed2a4dd2557495606d5d645a409691a5b0b56c645b591b0766e215b992740cde0ad786b5e9027a656b0f6ad206d11bb5326dc64b734ae48d4d93938054f4896d6c6c5a5b1b27600ed44cb748eed225650d5c13571515d5459835d0b17a275e99aad1bab4eeaf38abceab7151b1aa7a216b446b744ee11a5600ee44c ++
      wordBlock 18 7 0x13da5af6956d6b6c6d5b805b43793771⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible12Modes.m1074.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨223,
      wordBlock 18 60 0x76e72b06cb4172d4c6b8672e585b96353749558d956d159b2969025a469b0766e201bba476101dba478075e0ad786b5e8807a409eb4cac1dab0f6ad206d0f6b446ed481b5326e11bb9216e48db932558065a369b1696e019d89076932d1b4b9015575155dc5660d6c1b9e09d7a60ab46ead306b4c6ad3a6d4c16c2a5ba66b41d13806746d1ea4c ++
      wordBlock 18 17 0x1e16bb84ad690076d91e02d7ad2ee1ac6c6d5d806b437937514ddc5385656059585676159da5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible12Modes.m1074.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨238,
      wordBlock 18 60 0xb4172eceabb4a839921656c648d8cbda3daa949125a1b989126b4c9b0b66cadac1dab481b446ed446b5326dcd2b9216e48db932653b49880e6a4c9b256b44eb748eed220cb9834ee0d504398214dcc537414e1054c115504595318d10658d1a30869821a668699d8e89a3ae69704eb46ead306b446b744ee11a0d5a453b41a36a5203af48ae0da ++
      wordBlock 18 9 0x32768f6965adeb437839858f29652c69b2966cea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible12Modes.m1074.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨239,
      wordBlock 18 60 0xd61458c68f2965d549b296d05cb903433a50e11839921635863a58f2b6528094bda5a1b976526a1b9ad726c2d9b2b6b076ad402d11bb7192dd10b846ee485b9236ec640cc8833b20d5b25c90b513032e60e30838c614d0c537315510558419614658c1963468c21a66a32c28cb8a3a268eb9a62c2ac3badc540ce8868da8c81a520398816e44c ++
      wordBlock 18 7 0x2e12b9ad2e6dac9b6b6b485bb2b6d0de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible12Modes.m1074.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1074 : BetaIrreducible12Modes.m1074.Ranked models[3]! BetaPrefixes.p331 60 90 :=
  (((((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible12Rows2
