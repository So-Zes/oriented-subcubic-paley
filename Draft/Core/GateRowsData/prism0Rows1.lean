module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows1

def input0 : Chunk := ⟨0,
      wordBlock 18 55 0x18b1072a21d111785661b908e98253959758e5d9098d6a636398e5684ceab2a6b1acb8232e0a9b86b30262c0bcb1635c59d31710c99832674cc18b30f2d08af4235d41d350f205178152b0a17828b510ad4432b29ad4d5744e3a54d2b62039881572839d1748697a639aa103a8423ab08ee19ac08570223c585730e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m8868.check models[4]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 18 57 0x342f574445d14c74565e14c7856603a286d6a1b5e86e8a3ba297346624398a1663a2a168e85aca868ab1a2b3222cca9b8232e1a2c098f02d5c0bcb0650c5b432660cc18b3074cc344146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab2671650c59b3306c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m8868.check models[4]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 43 0x35674ab2831615c594038a9109d0547418c68a6f429bd4baa932bc8d4f439a2139a9536ad4dac6244589156a565d1117846a1b5986d7a1bac8b1823a60971d2635aa1222848ca123a95acac2a6b1acb3222cca9c098b0263c99d33062d0bcb50f2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m849.check models[4]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x5a339ca3272cadd111785661b90875663a60976425d9197656625e9a97a848ca133a95acab0d6ac60ac6b2cca9b807ae08cb846ae41ec098b02cec1983165ec5c432660cc08b302ccc18b507405178152b0a17828b510ad4432b29ad4a774355d138e9534ad880e62055ca0e745d21a5e86e6a639aa103a8423ab08ee19ac08570223c585730e9 ++
      wordBlock 18 1 0xcaf2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m7410.check models[4]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 18 58 0x625398b1072d39d14378531e15980e8a1b5a86d7a2d598e91a5cd198d6a848ca128e85a3a328295acab68ab1a2ac6b2cc88b32a6e08cc098b02d5c198316d1cc11b3062d0bcb50d1051b0289910cc8a6a02ea80bac635318d5434e319398553421670859e15cb0872cc9d132869425c509750e6385ab266aca0b82671650c59b3306c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m7410.check models[4]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 57 0x18b1072cae1a6086e421d598e9825d5997642625a9897a63639a97a848ca165685aca3222941eab2a6cc88b82a6e1acc098b0660c59831674c9983302bcc18b3074d08d750f205178152b0a17828b510ad4432b29ad4d5744e3a54ce9534ad880e62055ca0e745d21a5e86e6a639aa103a8423ab08ee19ac08570223c585730e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m3036.check models[4]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 18 57 0x1c14c745661ba28b56663a2a1232848ea128e85a3a328295acab68ecc88b32a6e0a9b868b0255c098b0263c0bcb0650c198316d5c99d33062cc1d330d1cc3cb42f2d41d350d1051b0289929a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab266aca0b82671650c59b3306c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m3036.check models[4]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 49 0x28423c085730e905478287510aaca6f5536ad9b1a86d7a2c60a123ab1acb32a70263c19832674d41d350f22ea15670362531ca359711a85a2ab07b02d1c58ac15100a180428829bc8a7592eaa54cf2536b1671a624421bac971d0151a0a1d042a9353c939ac744426359b82233060⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m1578.check models[4]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 55 0x1d11174565dd1086e423a60951d25d599758e5d9097646615998e566b9aa16b28995ab222ad99ac2a6cc2bb3222e08cb82a6e39ab9a2304cec198308cec43a7145ec59831a1ec98d73062cc1d3322b05178152b0a17828b510ad4432b29ad4d5744e3a54d2b6203988157283a1a5e98e6a8423ab08f0215c088f1615⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m2550.check models[4]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 18 53 0x18b1077441dd4386d7a1ba298e8a674ca0e8a85a3a322295acb32a6e1a2b86b30263c19430660c234716d5c99d33074cc34730f2ce31b42f2d4344146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab266aca0b82671650c59b3306c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m2550.check models[4]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 51 0x1679a624458b1074445dd10785662d638e9825474971d25d90976465d959866a625ea2656a8b5ac2a6cc88b8232e688c098308cec597b2660cc0b33062ce3a4145e054ac285e0a2d442b510caca6b5355d138e9533a54d2b62039ca0e745d21a5e86e6a639aa108eac23b866b0215c585730e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m1092.check models[4]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 18 52 0x62c41dd4378532166c86d7a635a99d3283a2a123a84a0a168e95aca868acc88b82330255c098b0263c0b570660c234710d1c5b573046ce11b42f2d43c8146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398e16ac99ab282e099c5943306c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m1092.check models[4]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 46 0x118c048e01440088e024440915252a4955925578975926d6926f44a3c928f54a4692cf24b466427490eae43ac92eb24dab0e2a4547418c68ca8839a211710574419b1066c69a95978469e1598b1822d598e982b0a9ac6b2cc88b32a72660c99d342f2d41d350f2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m930.check models[4]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 52 0x741d21b5eb846b30a9cc3c8a57436b193785523a5c83576cca5a46bb2671215cd9b012ab04c54246309478487512238a4f42957948f55b465811160469815972565db1a84eae808ca06b2eca9c018b0074c03cb367408c6844742abc947ac87564131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m8814.check models[4]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 45 0x14ac0a464427210bc9671a62455d07486d7a5c74a123aac60b846b0263c5c4330a97203aa423c03471215cd9b012ab04c54251e121d4488e29564a55e2daa548f2523d613ab84eb0231a2abc947ac875668c8804c68247436bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m7356.check models[4]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 42 0xab2a71674720d700d104c54246312238a4f429564a55e2daa549a95b469811a60565db1a84d6a13ab969d280a9a06b2eca9c018b0074c03cb3674062a4231a111d147ac62c421d59a3220131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m2982.check models[4]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 53 0x1b1a099d04ca929bd4b0a9343c931ac536ad611a62445891572a21d07485eb21b5e951d26159a123aac60b9a230262c098f1710cc2a73a60295d0b685720d5db3284e6a81a2a908f00d104aac251e121d548f5526a58111a91d018a908c68447451eb21d5904c6848a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m6870.check models[4]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 48 0xc585730e95846a1b5e941d2547497566aca9b82a6e688c098f3074ce9821395bb267366c04c54251e12238a4f42957948f5526a5811176c6a135a84eae6c60a023280a9bb2a70062c03cb3674062a444742abc947ac87564131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m2496.check models[4]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 44 0x29bd4e688536ad5d10624559b1a78469e15986d7a3a60a123a95acac2a6b1acb32a70263c99d330a9d0bcb5074d43c9c80e84e6a5a46a907aec99c0347122b04aac251e2957948f584d6947acc1980131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m6708.check models[4]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 41 0xa6f5536ad89157846a1b5ea123ab0a9c098f507460532a423c4857366c04aac246309478487512238a5592daa548f2523d56d1a6044613ab84eb25a74a02330062062a4231a111d0131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m876.check models[4]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 45 0x38a9151d0631a29bd4b0a9536ad611a62455dd107846a1b5e8e9825074a123ae688c098f2674720d65a469b50ea423c4854a4f42957948f5526a5811184d6a13aba02330062062a4231a111d0aaf2c1980131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m390.check models[4]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 56 0x343c931ac53441671062565cb1072c69d15985eb21a60971826159a16b2ac88ab2a6e1acb9a2302f2c59831674cc3cb3a60054b042b229dd4baa24e619670c728226345ab082e09ac58433069052ac151e0a1d429190a478427510aaca6f429bd4d4f44e6a54da9536ad891586d6a1b5e98d6a848ca123b0262c098f3062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m2478.check models[4]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 59 0x2e19ac085730e929a214d1059eb1895972c69d159869823a609756685acab2a6b1acb82a6e1acc0bcb1674cc3cb5074d43c8d4c34e6194ceb59c31ca08744d21b9e971466345ab082e09ac58433069052ac14ac0547828750a464291e109c8427510aaca6f429bd4d4f44e6a54dab62455d11186d7a635aa1232848eb82330262c098f3062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m2316.check models[4]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 58 0xcc98b32636203a8423ab08f0215c5854e688574419b106a565e11a785662c608e98295acac2a6b1acb322350f229dd4baa23530d398659c31ca08744d25c5198d16ac20b826b1610cc1a414ab052b0151e0a1d4291e109c8427510aaca6f5353d139a9536a54dab624458915744461b5a86d7a635aa1232848eb82330262c098f3062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m858.check models[4]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 58 0x517828b510cad8815a108f0223c5854b8a939a21611a58c69e159856b21d598e9825074951d26159ac6b350f229dd4baa23530d398659c31ca08744d21b9e971466345ab082e09acc1a414ab052b0151e0a1d4291e109c8427510aaca6f429bd4d4f44e6a54da9536ad891162455d11186d6a1b5e98d6a848eb82330262c098f3062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m372.check models[4]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 32 0x66c41e1598b5663a60a56b2b0a9ac6b2cc88c99832674cc18b42f2d41d350f20098802630123809110245494ab2557896ac26d6926f54a3d529194a47a427590eae4a72936a64dab⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m210.check models[4]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 30 0xa1d4427510aacaaf24e6a54dab62455d11186d7a635aa123ae08cc098f306204aac246309478488e604465a72c0188131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m2262.check models[4]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 25 0x139a9536a54dab624561b5a86d7a848ec098c12ab04c54251e121d4a55e523d56d196044613abc018848a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m318.check models[4]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 32 0x52ac28750a478427510aac4474536a5891586d6a1b5e98d6a848ec098c12ab09478488e2957948f5526a56d196044613aba0230131a091d048a936bc937ac76c426d59bb2233660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m156.check models[4]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 32 0xc537b3a4634244dc914ec89611a58c6983236148e5074951d2604c99922664ca0a568891a2257084e054ac42b510caca6a029ad4baa0534214d2b59e318951869425c50a1632aca0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m3408.check models[4]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism0Modes.m8868,[input0]⟩,⟨prism0Modes.m8868,[input1]⟩,⟨prism0Modes.m849,[input2]⟩,⟨prism0Modes.m7410,[input3]⟩,⟨prism0Modes.m7410,[input4]⟩,⟨prism0Modes.m3036,[input5]⟩,⟨prism0Modes.m3036,[input6]⟩,⟨prism0Modes.m1578,[input7]⟩,⟨prism0Modes.m2550,[input8]⟩,⟨prism0Modes.m2550,[input9]⟩,⟨prism0Modes.m1092,[input10]⟩,⟨prism0Modes.m1092,[input11]⟩,⟨prism0Modes.m930,[input12]⟩,⟨prism0Modes.m8814,[input13]⟩,⟨prism0Modes.m7356,[input14]⟩,⟨prism0Modes.m2982,[input15]⟩,⟨prism0Modes.m6870,[input16]⟩,⟨prism0Modes.m2496,[input17]⟩,⟨prism0Modes.m6708,[input18]⟩,⟨prism0Modes.m876,[input19]⟩,⟨prism0Modes.m390,[input20]⟩,⟨prism0Modes.m2478,[input21]⟩,⟨prism0Modes.m2316,[input22]⟩,⟨prism0Modes.m858,[input23]⟩,⟨prism0Modes.m372,[input24]⟩,⟨prism0Modes.m210,[input25]⟩,⟨prism0Modes.m2262,[input26]⟩,⟨prism0Modes.m318,[input27]⟩,⟨prism0Modes.m156,[input28]⟩,⟨prism0Modes.m3408,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span8868 : prism0Modes.m8868.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span849 : prism0Modes.m849.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7410 : prism0Modes.m7410.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span3036 : prism0Modes.m3036.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span1578 : prism0Modes.m1578.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span2550 : prism0Modes.m2550.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span1092 : prism0Modes.m1092.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span930 : prism0Modes.m930.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span8814 : prism0Modes.m8814.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span7356 : prism0Modes.m7356.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span2982 : prism0Modes.m2982.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span6870 : prism0Modes.m6870.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span2496 : prism0Modes.m2496.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span6708 : prism0Modes.m6708.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span876 : prism0Modes.m876.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span390 : prism0Modes.m390.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span2478 : prism0Modes.m2478.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span2316 : prism0Modes.m2316.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span858 : prism0Modes.m858.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span372 : prism0Modes.m372.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span210 : prism0Modes.m210.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span2262 : prism0Modes.m2262.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span318 : prism0Modes.m318.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span156 : prism0Modes.m156.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span3408 : prism0Modes.m3408.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism0Rows1
