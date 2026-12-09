module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows10

def input0 : Chunk := ⟨1,
      wordBlock 24 59 0x999ae69aba709abc169abc569abcd6ab4d18ac554bac5d53ad5173af554bb3554bb830eeb83c26b83ce6b9105cb9141db91444b91c26b91c66b9942eba30eeba342ec11330c2268dc55173c5a6b1c62173c6b6b0ccc12accc173ccc22eccc616cec173d06654d0e15cd0e794d46225d4678dd4e19dd4e794d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m236556.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 60 0xb83ce6b90444b90466b9046eb90c26b90ce6b9105cb910e6b910eeb91444b9146eb91ce6c0c333c0c713c1a656c1a6a5c1e302c4515cc45754c4c0eac5a2c1c5a2e6c5a681c833a5c8678dc9e382cc5173cc574bcc812acc8302ccc613ccc753cde225d0678dd1e1aad1e3a5d463a5d4678dd4819dd48794d5a226d5e3823506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 8 0xa864caab458db0654bb06d53b1519cb35444b3554bb83c66⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m197190.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 60 0xb15173b3554bb8346eb834cab83c26b83c66b8540bb9105cb91c26b91c66b950f1bb240dbb440bc1a6b1c430cac45173c45361c456a1c4e15cc5a0a8c5a2e1c5a68dc5a6a5c863a5c8678dc8c1aac9e384c9e3a5cc5233cc5613cc5713ccc173ccc318cd9226cd9302cde225d06794d0e654d0e794d191aad1e384d4679405589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x9abc16a7215c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m197190.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d02ab4d13b83ce6b880eeb8846eb90444b90c66b90ce6b9145cb91c66b91ce6ba00eeba046ebb240dbb540bc0c32ac1e302c226b1c2c302c452e6c45754c4815cc4e0eac55173c5a171c5a341c6368dcc5333cc560bcc570bcc5713cc5754cc8313cc8754ccc225ccc233ccc753cd015ccd0226cd5233cd9226cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 5 0xa8658daa30f1ab40eaab44c2ab4582⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m79092.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 60 0xa8ed28aa30eeab4118ab458aab4d0bb8342eb83c16b83c26b83c56b83cd6b8540bb9105cb91470b950f1ba342ec0c6b1c116b0c1906ec29670c430eec452e1c45361c4574bc45753c4668dc4e15cc5a0a8c5a6a5c630eec6b6b0cc5153cc5361cc5613cc570bcc6225ccc173ccc616ccc713cce15ccd5333cd9226cec23305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 4 0xa34d2aa830eea83ce6a8e19d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m79092.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 40 0x4e89d09533312346e2d95442da5412e954435942e3697944dad614f281d5b281d5b28c15b48c2603a66605b0b72217176b81696938496c3829743829ac2339b4acaa05d13a06ca5a9119cbb540bc03656c0668dc4668dc4c0eacde22529aae153478a72c173745813869d54ab219db8640dc590eecc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m39726.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 60 0xb0554bb0654bb3515cb3554bb830d6b8346eb83c26b83ce6b9046eb9105cb910e6b910eeb9142eb91444b9145cb91c26b91c66b91ce6bb0444c0c09dc0c302c0c713c19644c45754c5a6b1c5d0eec8e0eac9e382c9e3a5cc514bcc5333ccc32accc753d0678dd1e3a5d463a5d4668dd4678dd48794d5a226d5e1aad5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340dc4368dc5a0eecc5226cc815c ++
      wordBlock 24 3 0x9abae6a32c81af540b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m184068.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 60 0xb35541b3554bb830d6b834cab83c26b83c56b83c66b83cd6b83ce6b910e6b91444b91470b91c26bb140dc0c333c1912ac1a068c1a333c1a681c1a6a8c1a6b1c5a681c5a68dc5a6a5c8678dc8e794cc5161cc5613cc570bccc233ccc302ccc713cdc226d0e19dd0e794d191aad1e3a5d463a5d4678dd46794d4e794d5e22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 4 0xab41aaab44c2ab4d2ab06d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m184068.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 60 0xbb540bbb5444c0c09dc0c302c0c32ac0c713c1906ec19333c19644c1a06ec1a68dc1a6a5c1e302c43171c432a5c432e6c450d6c4515cc452e6c4574bc45754c5a2a5c5a2e6c5a681c5d0eecc5313cc560bcc5616cc570bcc8333cc8616ccc153ccc173ccc233ccc313ccc333ccc613ccc713ccc753cdd226cde225cde3023506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 6 0xb90ce6b91ce6bb0444bb140bbb1444bb340d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m26604.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 60 0xb91c26bb240dbb440bbb540bc06654c0c32ac1906ec190a8c196a8c196b0c1a068c1a2a5c1a333c1a670c1a681c1a68dc1a6a5c430cac430e6c436b0c452a1c456a1c4668dc4a15cc4e15cc5a0a8c5a2e1c5a344c5a68dc5a6a5c5a6b1cc514bcc5153cc5613cc570bccc173ccc233ccc302ccc318ccc616cd9226cde22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 5 0x9b3acaa34d2aa950f1b91444b91470⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m26604.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0xb83c26b83c66b83cd6b83ce6b8540bb90226b9046eb90ce6b910eeb91444c0c713c19a66c1a66ec1a881c43361c43ae6c4515cc45173c452e6c45754c45ae6c4815cc5a2c1c5a2e6c5a341c5a541c5a681c5e0eacc514bcc5616cc5b0bcc6225cc812acc8313cc842ecc881dccc153ccc313ccc333ccc613cd9226cde2253506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 8 0xa8658dab44c2ab450bab4582ab458dab48c2ab4d02ab519c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m22230.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0xa85d13a8618da950f1ab4118ab48c2ab4d0bab4d18b83816b83c26b83ce6b9142eb9181db91ce6bb240dbb440bc19444c1a0a8c1a644c1a6b1c43ae6c450f1c45173c4668dc4e15cc5a0f1c5a681c5a6a5c5a6a8cc5153cc5173cc5333cc5361cc5613cc574bcc5b0bcc6225ccc233ccc302ccc318cccb18cce15ccd922605589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x9b5a58a34d2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m22230.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0xab40eaab458dab4d02b0654bb06d53b1519cb35444b35544b830eeb83ce6b9105cb9145cb9146eb91c26b91ce6c0c0eac0c12ac0c713c19644c1a3a5c1a666c1a68dc452e6c4574bc45794c5a171c5a361c5a3a5c5a6b1c863a5c8e0eac9e382cc5173ccc333ccc713ccc753d0e1aad46225d48794d4e19dd5e225d5e3823506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 2 0xa7554ba864ca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m178236.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 60 0x9abc16ab4d18ab4d2ab1115cb15d61b3554bb8346eb834cab83c26b83c56b910e6b910eeb9142eb91470b91ce6c1a670c430eec4514bc45173c5a0f1c5a361c5a681c5a68dc5a6a5c8c1aac8e794c9e3a5cc5161cc560bcc5613cc570bccc153ccc233ccc313d0e15cd191aad1e384d1e3a5d4668dd4678dd4e794d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m178236.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0xab40eaab44c2ab450bab4582ab4d02ab4d13b830d6b83ca5b880eeb8846eb90ca5b90d61b910e6b9145cb91466b91ce6b9946eba342ec19644c1a3a5c2268dc29656c2c302c43361c4514bc45226c452e6c4574bc45794c5a171c636b1c6b6b1cc5154cc822ecc8794ccc302ccc313ccc32accc753cd5333ce0233cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 3 0xa3454ba8658daa30f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m60138.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 60 0xab4118ab44c2ab458aab4d0bab4d13b830e6b834cab83c16b83c56b9105cb9115cb91444b91470b91c26ba342ec1a668c430cac430eec43226c450f1c452e1c45361c456a1c4574bc45753c5a161c5a361c620f1c630eec636b0c6b6b0cc5153cc570bcc5713ccc153ccc1aaccc22eccc233ccc318ccc616cd5233cec233cec30205589806254b08c8d60a333010e4681113a52d5b182ec5415998c2622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 4 0xa8640da8e19daa31aaaa3d2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m60138.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 57 0xb9145cb91ce6c03656c0668dc0c0eac0c302c0c313c0c333c0c713c19333c19384c19666c1a0eec1a3a5c1a68dc1e302c43171c432e6c43361c436b1c4515cc45226c4574bc45794c4815cc4e0eac5a171c5a361cc5333cc5656cc574bcc822ecc8302cc8616cc8794ccc153ccc233ccc333ccc7533506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m20772.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 59 0xab440bab4d0bab4d2ab91ca5b950f1bb240dbb2444bb540bc191aac19384c19670c196a8c1a328c1a333c430eec43226c4378ac450f1c45153c45361c45753c4668dc4e15cc5a0f1c5a384c5a68dc5a6a5c5a6b1cc5153cc5173cc5333cc560bcc574bcc5753ccc153ccc1aaccc233ccc318ccc616ccc656cd922605589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m20772.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 59 0xa32c81b91444b91c26b91ce6bb0444bb1444c0c19dc0c313c0c333c0c713c1906ec190eec19333c19644c1a0eec1a3a5c1a66ec1a681c1a68dc43171c4515cc45226c4574bc45794c4a0eec5a2c1c5a361c5a6a5c5d0eecc5333cc560bcc5754cc8333cc8713cc8794ccc153ccc1aaccc233ccc32accc613ccc753cdd2263506b135a42e4e0d2a4f481d705a667291737468137601aa988a5ca86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m7650.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 60 0xb91c26c0c058c0c318c1912ac191aac19384c196b0c1a068c1a128c1a328c1a333c1a3a5c1a670c1a681c1a68dc430cac432e6c4378ac450f1c452a1c456a1c4574bc4a15cc5a0a8c5a0f1c5a384c5a681c5a68dc5a6a5cc4226cc5161cc5361cc5613cc570bcc5713cc5753ccc153ccc22eccc302ccc318ccc333ccc616cdc22605589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656 ++
      wordBlock 24 5 0xb83c16b9141db91444b9145cb91470⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m7650.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 37 0x746a2594ea1d94ea9d9a9cd6a3209da3450bab44caab458ab83c16b83ce6c1906ec1a2a5c432e6c4574bc5a2c1c5a361cc560bcc570bcc5753ccc12accc75308c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a3248da86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m20286.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 43 0x35e40d4f4d2a4f5813519d545998165a36565a38d662288162289d62cb0b70619d72915c729a5c74689d76219d76281d762881872ae1872ca594eca59722259a9a5c9ab226a11444a1146ea34d13a830eeab41aaab4d13ab4d2ab8342eb91444c0c302c19656c1a68dc430eec45173c5a0f1c5a6b1cc5233ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m178074.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 19 0xa8618dab4d0bb830e6b9145cc1a6a5c430e6c4514bc45153c5a6a5cc5153ccc3132ec5535998e67291847468a597238dab4182b83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m196893.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01211.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 25 0xb05553b15d73b72c9dc8638dc8e79dd0638dd0e79dd4e79d25a54125aae12ec5534b478a4b48c25998e66c5b0b6ec8137468a5929384929d5497238dab4182b4640db83456cc530bd99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m374040.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 42 0x76218d76288d7628b186bad6872d41875d4b97239d972c8d9a9a449a9ad69ab216a11466a32c81a32c8da32c9da34d02a34d0ba830d6a8618da861a5b830e6b83466b9145cc0c32ac19644c1966ec1a6a5c430e6c4514bc45153cc5153ccc153ccc313ccc32a2ec5535998e67291847468a5ab4182b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m255942.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 21 0x2ec55353478a5998e672918472c1737458137468a5869d5497238dab219dab4182b83456b8640dc590eec5a141cc3226cc530b0518e60a238d2eb41659e825⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m216576.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 28 0x8b438a8f530b90e39d935d4ba55d73ad5d73b15d73b461a5c8e79dd0e79dd19184d4e79dd830d6d830e625a5414b478a4b48c25998e66c5b0b7291847468a5929d5497238dab4182b46ca5b7219db83456d99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m360918.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 41 0x5a38ee62288d6228b170618d729a5676288d7628b186bad6875d4b94e39d94ec9d9ab216a1145ca11466a34d0ba8618da861a5b910e6b9145cb91466c0c313c19666c1a6a5c430d6c430e6c4514bc45153c5a681c5a6a5ccc153ccc313ccc32a2ec5535998e67291847468a597238dab4182b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m203454.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 42 0x729a5676218d76288d7628b1872d41875d4b94e39d972c9d9a92169a9a449a9ad6a1145ca11466a32c9da34d02a34d0ba830d6a8618da861a5ab4d02ab4d0bb830d6b830e6b9145cc0c32ac1966ec430e6c4514bc45153c5a681c5a6a5ccc153ccc313ccc32a2ec5535998e67291847468a597238db83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m199080.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 43 0x705153729a5676218d76288d7628b1875d4b94e39d94ec9d972c8d972c9d9a92169a9a449a9ad6a1145ca11466a32c81a32c8da32c9da34d0ba8618da861a5ab4d02b83466b9145cc0c313c1966ec1a681c1a6a5c430e6cc514bcc5313ccc153ccc313ccc32a2ec5535998e67291847468a597238dab4182b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m80982.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m236556,[input0]⟩,⟨cubeModes.m197190,[input1]⟩,⟨cubeModes.m197190,[input2]⟩,⟨cubeModes.m79092,[input3]⟩,⟨cubeModes.m79092,[input4]⟩,⟨cubeModes.m39726,[input5]⟩,⟨cubeModes.m184068,[input6]⟩,⟨cubeModes.m184068,[input7]⟩,⟨cubeModes.m26604,[input8]⟩,⟨cubeModes.m26604,[input9]⟩,⟨cubeModes.m22230,[input10]⟩,⟨cubeModes.m22230,[input11]⟩,⟨cubeModes.m178236,[input12]⟩,⟨cubeModes.m178236,[input13]⟩,⟨cubeModes.m60138,[input14]⟩,⟨cubeModes.m60138,[input15]⟩,⟨cubeModes.m20772,[input16]⟩,⟨cubeModes.m20772,[input17]⟩,⟨cubeModes.m7650,[input18]⟩,⟨cubeModes.m7650,[input19]⟩,⟨cubeModes.m20286,[input20]⟩,⟨cubeModes.m178074,[input21]⟩,⟨cubeModes.m196893,[input22]⟩,⟨cubeModes.m374040,[input23]⟩,⟨cubeModes.m255942,[input24]⟩,⟨cubeModes.m216576,[input25]⟩,⟨cubeModes.m360918,[input26]⟩,⟨cubeModes.m203454,[input27]⟩,⟨cubeModes.m199080,[input28]⟩,⟨cubeModes.m80982,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span236556 : cubeModes.m236556.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span197190 : cubeModes.m197190.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span79092 : cubeModes.m79092.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span39726 : cubeModes.m39726.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span184068 : cubeModes.m184068.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span26604 : cubeModes.m26604.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span22230 : cubeModes.m22230.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span178236 : cubeModes.m178236.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span60138 : cubeModes.m60138.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span20772 : cubeModes.m20772.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span7650 : cubeModes.m7650.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span20286 : cubeModes.m20286.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span178074 : cubeModes.m178074.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span196893 : cubeModes.m196893.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span374040 : cubeModes.m374040.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span255942 : cubeModes.m255942.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span216576 : cubeModes.m216576.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span360918 : cubeModes.m360918.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span203454 : cubeModes.m203454.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span199080 : cubeModes.m199080.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span80982 : cubeModes.m80982.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows10
