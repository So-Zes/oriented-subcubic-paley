module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows6

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0xa3419da35444a860eaa9119ca9519cab454bab48c2ab4d2aab519cb8346eb83ce6b90c66b910eeb91226b91444bb5444c0c333c190eec19333c19384c1a68dc1a6b1c1aa66c45173c45226c452e6c4574bc458d6c45ae6c4815cc4e0eac5a171c5a2a5c5a8c1c5aae6cc515ccc5173cc5333cc560bcc8302cc8656ccc7533506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 2 0xa32541a32ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m22932.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 58 0x9b5a58a34d2aa8658da86d54a950f1ab450bab4541ab478aab4d2ab834cab83816b83ce6b8540bb91444b9181db950f1bb240dc0cb18c190eec191aac19a66c1a6b1c43226c4378ac43ae6c450f1c4e15cc5a225c5aae1cc5173cc5753ccc233ccc302ccc42eccc713cce15ccd9226cd9302cda225cde22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m22932.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0xa8654bab319dab450bb830f1b8346eb83816b83cd6b9005cb9105cb910eeb91444b91ce6bb040dbb1444bb340dc0c19dc0c302c190eec19384c1a3a5c1a46ec1a881c1aa66c43171c43ae6c45226c452e6c5a281c5a361c5a6b1c5a8c1cc4225cc515ccc5333cc560bcc5754cc842ecc8754ccc12accc233ccc302ccc713ccc81d3506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340dc4368dc5a0eecc5226cc815c ++
      wordBlock 24 8 0x9ab2269abae69abc56a11444a3289da3489da34d13a83d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m9810.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0xab458aab48c2ab4d13b830eeb834cab83816b838d6b83c26b9142eb91444b9181db91c26b91ca5c0ca58c1912ac192a5c196b0c1a068c1a384c1a468c4378ac43ae6c452a1c45361c4554bc45ae1c5a0f1c5a2a5c5a361c5a384c5a544c5a68dc5a8c1c5aae1cc4226cc540bcc5613cc5b0bccc1aaccc226ccc233ccc302ccc616cccb1805589806254b08c8d60a333010e4681113a52d5b182ec5415a3670622b0b62c88194eca8972384a11ca5c0c656c19302 ++
      wordBlock 24 5 0x9abcd6a34898a34d13ab4302ab440b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m9810.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 34 0x4f478a51eca56298d662c17362c8c27058137298167298d67620f1875b0b9a9d54a1115ca3219da3454ba8640dab440bab454bc0c1aac1a3a5c5a225c5a3a506346e08e89d11533335a5414f48c262c813705b0b7621719a9384a86ca5b9119cc43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m60840.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 15 0xc91301126602248d25ab6126b6d649eda54b46ca6ec0336ec913929d94935b4bb7201db7248dd9902ed99266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m354870.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 33 0x7620b194ea9d9abc169abc56a11c66a83cd6ab44c2b9105cc0c12ac0c713c1906ec45753c5a2a5c5a2e1c5a341ccc613ccc75306248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a3248da86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m236772.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 23 0xc722c1cd5033cf560bcf570b06248d08c91310554b2ab6d635a4814f490251eda562c913705b4b719a6675a881875b4b9a9244a32481a86da5ba9444c19266c436d6cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m118674.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 35 0x94ea9d972b9d9a9c169abc16a1105ca83cd6ab44cab83c56b83c66b9105cc4574bc5a2a5c5a2c1c5a341cc570bccc12accc61306248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a3248da86da5c19244c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m197406.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 36 0x972a1d9a9c16a83cd6ab44c2ab458ab83c56b83cd6b83ce6b9105cb91c26b91ce6c0c12ac1906ec432e6c5a281c5a2c1cc560bcc5713ccc12accc613ccc75306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a32481a86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m79308.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 21 0xc592e6cce01d29aae135a4814f490253478a62c90262c913705b4b72c173745813869d54875b4b9a9244a32481a86da5ab219db8640dc19244c436d6cc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m39942.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 39 0x706ba594eb9d9722819abc569abcd6a3209da83ce6ab4582ab458ab83c66b9105cb91c26b91ce6c0c12ac1906ec1a2a5c432e6c4574bc5a361cc5613cc5713ccc12accc61306248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m184284.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 34 0x9abc16a3209dab44c2ab44caab450bab4582b83c16b83ce6b9105cb91c26b91c66c5a2a5c5a2c1c5a2e1c5a361cc560bcc5613cc5713cc5753ccc12accc61306248d08c9131112662ab6d635a4814f490251eda562c902705b4b875b4b9a9244c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m66186.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 35 0x94ea9d94eb9d9a9c169abcd6ab44cab83c26b83c56b9105cc0c12ac432e6c5a2c1c5a361cc5613cc570bcc574bcc5753ccc12accc613ccc75306248d08c9131112662ab6d635a4814f490251eda562c902705b4b875b4ba32481a3248da86da5c19244c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m26820.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 23 0x2ab6d63526b135a4814e4d2a4f490251eda553678d624b0b62c902705b4b72d17386dd53875b4b989a5c9a9244a32481a3248da86da5ab619dc09656c19244c436d6c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m13698.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 35 0x746aa594ea9d972281972b9d9a9c169abc16a3209da83cd6ab44caab458ab83c26b9105cb91c66c1906ec432e6c5a2a5c5a361cc560bccc12accc75306248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m22446.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 34 0x94ea1d972b9d9abc16ab44cab83c56b83cd6b9105cb91c26b91ce6c0c12ac432e6c5a281c5a2c1cc560bccc613ccc75306248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a3248da86da5c19244c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m60354.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 44 0x2ec54b4f5d53519d5451e78d535d535a38165a38d662289d629a5c62cb0b70517370619d72919c729a6674681d76219d76288176289d94e3a594eca5972225972ca59a92269a9a5c9aba66a1146ea34d2aa830eea8619dab40eaab4d2ab9142eb91444c0c333c19656c1a68dc1a6b1c430eec45173c5a171c5a6b1ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m197244.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 43 0x2d5b0b4f581351e78d5998165a38d6629a6662cb0b70517370619d72919c729a5c729a6674681d76281d76288186bae6872d61875d5394e22594eca59723a59a9a5c9ab226a11444a1146ea32ca5a34d2aa8619dab40eaab4d2ab830eeb8346eb910eeb91444c0c302c19656c1a68dc1a6b1c430eec5a171cc5233ccc173ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m22284.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 44 0x519d545a381662289d62cb0b70619d72915c72919c729a5c74681d76219d76281d762881872ae1872d6194e22594eca5972ca59a9a5c9abae6a11444a1146ea34d2aa830eea8619dab40eaab41aaab4d13ab4d2ab8346eb9142eb91444c0c333c19656c1a68dc1a6b1c430eec45173c5a171c5a6b1cc5233cc5333ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m178290.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 46 0x4f5d1351e78d535d535998165a38165a38d662289d62cb0b70517370619d72919c729a5c729a6674681d76219d76281d76288186bae6872ae1872ca5872d61875d5394e22594e3a594eca59723a59a9a5c9abae6a11444a1146ea830eea8619dab40eaab4d2ab8342eb8346eb910eeb9142eb91444c0c333c19656c1a6b1c430eec5a171cc5333ccc173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m60192.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 44 0x51e78d535d535a38165a38d662289d629a5c62cb0b72919c729a5c74689d76281d76289d86bae6875d5394e22594e3a594eca5972225972ca59a9ae69aba66a11444a34d2aa8619dab40eaab41aaab4d13ab4d2ab8346eb9142eb91444b9146ec0c302c19656c1a68dc1a6b1c430eec45173c5a0f1c5a68dc5a6b1cc5233ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m20826.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 44 0x2d5b0b2ec40b51e78d5998165a381672919c74681d74689d76219d76288176289d86bae6872d61875d5394e22594eca5972ca59a9a5c9abae6a11444a8619dab40eaab41aaab4d13ab4d2ab8346eb910eeb9142eb91444b9146ec0c302c19656c1a6b1c430eec45173c5a0f1c5a171c5a68dcc5173cc5233cc5333ccc233ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m7704.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 27 0x94ea8da34133b91c16b91c56b91cd6c0c70bc1905cc1a09dc5a09dc5a6f1cc5033ccc033ccc74b06248d08c9131112662ab6d635a4814f490251eda562c913875b4b9a9244a32481a3248da86da5c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m20340.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 60 0x8f5b0b96e23397278d972c81972c9d9abac19abad69b5a5ca32c81a34d0ba45d54a838d6a9319dad5173af554bb0654bb1119cb15173b3554bb838d6b90233b9081db910e6b9145cc0668dc0c32ac0c89dc1a681c1a6a5c1c302c45ae6c4b0eec4d15cc5a6a5c5aae6c8c1aac8e1aac9e382ccc313ccc81dd05794d063a5d5e1aad5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13b8340dc4368dc5a0eecc5226cc815c ++
      wordBlock 24 2 0x875d448ecd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m205614.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 60 0x9abad69b2a5c9b5a58a55d61a85d13a8618dab4d18ad5d61af4541af554bb0554bb1119db15d61b35541b83226b838d6b91470b950f1bb540bc0cb18c19a66c43ae6c45153c4554bc456a1c45ae1c4c0eec4e15cc5a6a5c5a6a8c5aae1c8e794c9e384cc5153cc5161ccc816cce15ccd9226cde225d06794d46794d5a384d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 6 0x8f4b18972c8d9743829a96709a9ad69ab670⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m205614.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 27 0xa30ee11119c1151732d53332ec30235a3a535e3a54f454b53554b59946e6226b162965670678d7297947626b186b8d69728819a98d6a11a5ca34b0bab4b0bb83ae6b91ae6c0cd2ac45d53c5ad61cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m30654.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 60 0xa8ed13a8ed2aaa30f1ac554bad0d61ad515caf540bb0654bb1119cb1519cb3519cb830e6b880eeb910e6b9115cb91433b9145cba346ebb040dbb1444c0c32ac226b1c45794c4d15cc5a681c5d0eec6368dc6b6b1c8e1aac9e382ccc213ccc313ce0173ce0333cec333d0678dd463a5d4678dd48794d5e225d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 9 0x96e382972c81972c9d9992269a9d139ab2169abac19abaf19b0aca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m243522.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 60 0x999ae69a9d549ab2169ab3029abad69b3acaa8e19daa31aaab440bab4d0baf454bb05d61b06d54b3554bb8140db830d6b830e6b83466b91470ba346ec196a5c1a668c226b1c29670c4378ac4514bc456a1c4a15cc6b6b0c86794c8e794c9e3a5cc5161ccc153ccc22ecec302d0e15cd191aad193a5d1e3a5d46225d5e384d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656 ++
      wordBlock 24 2 0x95eca5972c8d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m243522.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 39 0x9abad6a32c81a32c8da3454ba838d6a8618da9619dab440bab48c2ab4d0bb83426b83816b910e6b91226b9145cc0c0eac0c1aac0c313c0c32ac1966ec19a66c1a3a5c4268dc430e6c45153c5a161c5a225c5a3a5c5a541c5a681c5a8c1c5aae1cc5153cc540bcc5813cc5b0bccc1aaccc213ccc813⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m9513.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m22932,[input0]⟩,⟨cubeModes.m22932,[input1]⟩,⟨cubeModes.m9810,[input2]⟩,⟨cubeModes.m9810,[input3]⟩,⟨cubeModes.m60840,[input4]⟩,⟨cubeModes.m354870,[input5]⟩,⟨cubeModes.m236772,[input6]⟩,⟨cubeModes.m118674,[input7]⟩,⟨cubeModes.m197406,[input8]⟩,⟨cubeModes.m79308,[input9]⟩,⟨cubeModes.m39942,[input10]⟩,⟨cubeModes.m184284,[input11]⟩,⟨cubeModes.m66186,[input12]⟩,⟨cubeModes.m26820,[input13]⟩,⟨cubeModes.m13698,[input14]⟩,⟨cubeModes.m22446,[input15]⟩,⟨cubeModes.m60354,[input16]⟩,⟨cubeModes.m197244,[input17]⟩,⟨cubeModes.m22284,[input18]⟩,⟨cubeModes.m178290,[input19]⟩,⟨cubeModes.m60192,[input20]⟩,⟨cubeModes.m20826,[input21]⟩,⟨cubeModes.m7704,[input22]⟩,⟨cubeModes.m20340,[input23]⟩,⟨cubeModes.m205614,[input24]⟩,⟨cubeModes.m205614,[input25]⟩,⟨cubeModes.m30654,[input26]⟩,⟨cubeModes.m243522,[input27]⟩,⟨cubeModes.m243522,[input28]⟩,⟨cubeModes.m9513,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span22932 : cubeModes.m22932.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span9810 : cubeModes.m9810.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span60840 : cubeModes.m60840.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span354870 : cubeModes.m354870.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span236772 : cubeModes.m236772.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span118674 : cubeModes.m118674.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span197406 : cubeModes.m197406.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span79308 : cubeModes.m79308.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span39942 : cubeModes.m39942.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span184284 : cubeModes.m184284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span66186 : cubeModes.m66186.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span26820 : cubeModes.m26820.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span13698 : cubeModes.m13698.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span22446 : cubeModes.m22446.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span60354 : cubeModes.m60354.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span197244 : cubeModes.m197244.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span22284 : cubeModes.m22284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span178290 : cubeModes.m178290.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span60192 : cubeModes.m60192.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span20826 : cubeModes.m20826.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span7704 : cubeModes.m7704.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span20340 : cubeModes.m20340.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span205614 : cubeModes.m205614.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span30654 : cubeModes.m30654.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span243522 : cubeModes.m243522.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span9513 : cubeModes.m9513.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows6
