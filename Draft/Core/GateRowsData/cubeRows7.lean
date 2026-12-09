module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows7

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab6569abac1a34d0ba45d54a55173a83d61ab319dab4302ac554bad5173af515cb15173b1519cb3554bb838d6b83ca5b83d61b9081db91426b9145cb91466bb1444c0c32ac1a46ec1a881c45794c4b0eec4d15cc5a3a5c5a681c5d0eec8e0eac9e382cc514bccc153ccc19dccc313d0e19dd1e3a5d5e1aad5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 7 0x8ecd538f5b0b96e23397278d972c81988d549a9d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m186660.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 60 0x9ab6709abad69b1a5c9b3acaa83d0aab478aab48c2ab4d0bab4d18ac5d13af554bb15173b3554bb830e6b83226b83466b838d6b910e6b9181dbb1444c19a66c450e1c4554bc456a1c45ae1c5a6a5c5a6a8c5aae1c8e19dcc5161cc5813ccc1aacdc226d0e654d19384d1e384d4668dd4678dd4e19dd4e794d5e225d5e38405589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x972c9d9a9d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m186660.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab6569abac1a8ed13a9419da9619da9e1aaa9ed2aaa30f1ab319db838d6b83ca5b83d61b90ca5b910e6b91233b91433b9145cba046ebb040dbb140bc0c32ac0c89dc19a66c1a881c29333c45794c5a3a5c5a541c5d0eec62171c636b1c6b171cc540bcc5b0bcc8656cc8794ccc213ccc313cd0333cd515ccdd226ce0233cec3023506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13b8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 9 0x96823396e23396e382970384972c81972c8d999226999a669a9ad6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m68562.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0x95eca595eca8972c8d999a669a92169a9d549ab6709aba569aba709abad6a83d0aa86d54a8c1aaaa31aaab478aab48c2ab4d18b830e6b83226b83426b83816b91670b91ca5ba30eebb140dc19a66c29330c43226c4378ac45153c4a15cc5a544c5aae1c630eec6b6b0cc5213cc540bccc22ecccb18cd5173cdc226cec233cec30205589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m68562.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0xa32c8da32c9da34d02a35444a838d6a860caa8640da9619dab48c2b838d6b83ca5b90d61b91233b91433b91466c0668dc0c19dc0c313c0c89dc19384c19a66c1a66ec1a681c1a881c1aa66c1e302c43161c433a5c4514bc45226c45794c4b0eec5a3a5c5a681c5a8c1c5e0eacc5154cc5794cc5b0bcc8794ccc1aaccc21d3506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 5 0x9a9d13a06d13a1145ca11466a32c81⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m29196.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 60 0x9b5a58a06ca5a11d18a32d18a34d18a830e6a838d6a85d13a86194a863a5a950f1ab4541ab478aab4d0bab4d18b830e6b9181dbb540bc19644c1966ec19a66c1a6a5c4378ac438d6c43ae6c4514bc456a1c4668dc4a15cc4e15cc5a225c5aae1cc5153cc5161cc5213cc554bcc5b0bccc153ccc1aaccc656cd9226cde22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x9abad69b3aca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m29196.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 39 0x35281d53689d72d81397639d98942ea1219dab640dc090eec5b0e6c5b2261163a512146e12554b293ae652678d604b0b62a881701a66725173a02ca5a84d13a9619dbb1444c01656c4268dc4b0eecdc30205289d0a433310946e29bae63526b14e4d2a72d17386dd53989a5cab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m16074.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 38 0x35e3a54f540b4f554b51944451946e51954453554b59942e59944459946e5a342e6226b162965670678d72965672979474668d74678d7626b176278d86b8d687289d94e81d97281d97289da11a5ca83ae6ab4acaab4b0bb83a66b83ae6b91a5cb91ae6c0cd2ac1aca5c45d53c5aca5cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m11700.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 30 0x552330a342e10e81d51eca56220f162c8c27058137298d6875b0ba1115ca3454ba8640dab454bc0c1aac1a3a5c43226c5a3a506346e08e89d11533335a5414f48c2629816705b0b7621719a9384a86ca5b9119cc43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m67104.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 36 0x6240d0a342e10e81d1112261152332ab65635aae14f478a7058137298d6875b0b9a9d54a1115ca8640dab454bc0c1aac43226c5a3a506346e08e89d11533335a5414f48c262981662c813705b0b7621719a9384a3240da3440ba86ca5b9119cc19226c1a225c43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m10242.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 47 0x9a9c169b4acaa861a5a8cd2aaa30eeab40caab44c2ab44caab4582ab4d0bb830e6b83c26b83c56b83ce6b9105cb91466b91c66b91ce6ba30eeba346ebb240dbb540bc0c12ac0c313c1906ec19644c1a681c2268dc29656c430d6c430e6c432e6c4514bc45153c4668dc5a161c5a2a5c630eecc514bcc5153cc5613cc5713ccc32accc613cde225cec173cec233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m79011.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0x9b4acaaa30eeab44c2ab450bab458dab4d02ab519cad5173af5544af554bb0654bb1115cb90466b90c26b90c66b9145cb91ce6ba046eba30eeba30f1ba342ebb240dc19644c226b1c2c333c45754c5a2e6c5a361c5e0eac6b6b1c8e1aac9e382cc832accc32accc613ccc713d0e1aad19384d1e3a5d4668dd48794d5e225d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 10 0x972c8d972c9d974382988cee999226999ae69a9ad69a9cd69abaf19abcd6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m256158.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 60 0x9a9c569abc169abcd69ac2339b2a5c9b5a58a8ed28aa31aaab40caab4118ab44caab4d0bac5d13ad5173b1119db15173b15d61b83466b83c66b91c26ba30eebb540bc2c670c430d6c45361c4668dc4e15cc55173c5a344c6b6b0c8678dc8e794cc514bcc5753ccc12accc616cec233d06654d0e794d4678dd4e19dd4e794d5a22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656 ++
      wordBlock 24 2 0x972a9d9a9c16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m256158.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 40 0x70e19d71517374e81d95a22595a3a595eca5983a66991a5c991ae6999226a0cd2aa1aca5a8c0eaa8c1aaa8e19daa30eeb9942eb9946eba30eeba342ec226b1c29656c55173c62171cd5233cd5333cec2330438d610554b1063a5619a6661a88175a881a29444a2cd13aacd13ba9444c3268dc34302cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m138060.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 36 0x72c953ab258dc592e604e89d09533312346e2e954435942e3697944dad614f281d59a8c1605b0b72217176b8169743829ac2339b4acaa06ca5a9119cbb440bbb540bc03656c4668dc4c0eacda225cde22529aae153478a72c173745813869d54ab219db8640dc590eecc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m98694.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 40 0x9a9a449abc169abcd6ab450bab458ab0554bb05d53b1115cb15173b3554bb830d6b830e6b83466b83c16b83c66b83cd6b910e6b91466b91c66c0c12ac0c313c19644c1a2a5c4514bc45153c45753c5a161c5a341c5a681c5a6a5c863a5c8e19dcc514bcc5153cc5313cc570bccc32ad463a5d4668dd4e19d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m183987.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 36 0x66b8d6834b0b8ac3828ccd538f4302a45d53a7554bad5173af540bb0554bb1115cb1119cc8678dc8c0eac8e19dc9e3a5d0678dd0e19dd4e19dd5e22525a54125aae14b478a4b48c26c58136c5b0b6ec813929384929d54b4640db46ca5b7219db7240dd83226d83656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m361134.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 60 0xac554bac5d54ad0d61ad5173af454baf515caf540bb3554bb83c26b83ce6b880eeb91466b91c26b91c66b990eeba00eeba00f1ba046ebb1444bb340dc0c32ac1a6a5c29333c45754c5a341c5d0eec6368dc636b1c6b6b1c9e3a5cc5713cc832accc21dccc613cd015ccec302d0e1aad46225d463a5d48794d4e19dd5a3a5d5e1aa3506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 10 0x988cd6988cee991233999226999ae69ab2c19abac19abc569abcd6ab319d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m243036.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 60 0x9abcd69b1a5c9b3acaa9619dab44caab4d0bac5d61ad5173af454baf554bb06d54b3554bb830d6b830e6b83c66b83ce6b9145cb91c26ba30eeba342ec1a6a8c29670c452a1c452e1c4574bc4a15cc5a6a5c6b6b0c9e384cc560bccc12accc153ccc318ccc616cd5173cd5333cec302d06794d0e19dd191aad46225d46794d5e22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656 ++
      wordBlock 24 6 0x9992269a9c169ab2c29aba709abc169abc56⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m243036.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 60 0xb1119cb1515cb15173b35444b3554bb830d6b830e6b83466b83c26b83ce6b90ce6b9145cb91ce6bb440dc0c09dc0c313c0c32ac0c713c19644c1e302c432a5c432e6c45754c4b0eec4d15cc5a2e6c5e0eac833a5c8c1aac8e0eac9e382c9e3a5cc514bcc5616cc5713cc8616ccc313d0e1aad4678dd48794d5e1aad5e2253506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 4 0xa83ce6a8658db0654bb1115c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m203670.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 60 0xb830d6b830e6b83c66bb140dbb540bc1912ac196a5c196a8c1a6a8c430cac4514bc45161c452a1c4668dc4c0eec5a0a8c5a161c5a2a5c5a344c5a6a5c8378ac8c1aac8e19dc8e794c9e384c9e3a5cc514bcc5161cc5613cc570bcc5753ccc318ccc616cdc226d0e654d191aad1e384d1e3a5d46794d4e794d5a3a5d5e22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 10 0xa75541a7554ba9619dab4d02ab4d0bb05d53b06d54b1115cb15173b15d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m203670.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 60 0xb9105cb9145cb91c26b91c66ba00eeba00f1ba046eba30eeba30f1ba346ebb0444bb1444bb240dc0c09dc0c12ac0c32ac19644c19666c1e302c226b1c29656c432a5c432e6c45754c4a0eec55173c5e0eac6368dc6b6b1cc5313cc5713cc574bcc832acc8616cc8754ccc21dccc313ccc613cd0333cd515ccdc302cec173cec3023506b135a42e4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 12 0xa8358da83ce6a8658da8ed2aa9619daa30eeab450bab458dab519cb83c66b90c26b90ce6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m85572.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 60 0xab450bab458aab4d0bb830d6b830e6b83466b83c16b9105cb91470b91c26ba30eeba342ebb240dbb540bc0e654c116b0c1966ec1a328c1a644c22333c29302c296b0c2c302c430d6c4514bc45361c4668dc4e15cc55173c5a0a8c5a6a5c6b6b0cc5613cc570bcc574bccc12accc153ccc318ccc616ccc753cde225cec17305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 7 0x9b5a58a34d0ba34d18a8e19da9619daa30eeaa31aa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m85572.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 36 0x59bc2e72d953809a5c86d373976a1d976b9dab658dc9b0ee08b8d61163a512554b293ae652678d601a66604b0b76a88184dd53a02ca5a84d13a9619dbb1444c01656c0268dc4268dc4b0ee05289d0a433310946e3526b14e4d2a624b0b72d17386dd53989a5cab619dc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m190548.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 60 0x9abc169abc56ab44caab458dab48c2af515caf540baf5544af554bb0654bb06d53b35544b83816b9005cb90233b9081db90ce6b91233b91426b91ce6c1a46ec1a881c1aa66c1e302c45754c45ae6c5a281c5a2e6c5a361c5a681c5aae6c9e0eac9e382cc8313ccc713ccc81dcde302d1e1aad4668dd5e1aad5e225d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 9 0x874aca8b4b0b972b9d972c81972c8d9743829a9ad69a9cd69ab656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m199296.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 60 0x9a96709a9c169a9c569a9cd69abc169b2a5c9b4a589b4aca9b5a58a86194ab4382ab48c2ab4d0bab4d18ad5d61b1115cb3554bb83816b83c66b83cd6b91426b91c66b950f1c4514bc45ae1c5a2e1c5a344c5a544c5a6a8c5aae1c8c1aac9e3a5cc5153cc5b0bccc616cde225d0e15cd0e654d191aad1e384d4678dd5a22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x972b9d972c8d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m199296.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 60 0x9abc169b4acaa8658da9519caa30f1ab4382ab450bab48c2b83c66b9081db90c26b90ce6b9145cb91c26b91ce6ba00eeba046eba342ec1a46ec4554bc45754c4815cc5a2e6c5a361c5a541c5a8c1c5aae6c6368dc6b6b1cc5754cc812acc832acc8713ccc81dcd015ccd0233cd5333cda226ce0333cec173cec302cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 9 0x972b9d972c81972c8d972c9d974382988cee9992269a96569a9c16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m81198.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m186660,[input0]⟩,⟨cubeModes.m186660,[input1]⟩,⟨cubeModes.m68562,[input2]⟩,⟨cubeModes.m68562,[input3]⟩,⟨cubeModes.m29196,[input4]⟩,⟨cubeModes.m29196,[input5]⟩,⟨cubeModes.m16074,[input6]⟩,⟨cubeModes.m11700,[input7]⟩,⟨cubeModes.m67104,[input8]⟩,⟨cubeModes.m10242,[input9]⟩,⟨cubeModes.m79011,[input10]⟩,⟨cubeModes.m256158,[input11]⟩,⟨cubeModes.m256158,[input12]⟩,⟨cubeModes.m138060,[input13]⟩,⟨cubeModes.m98694,[input14]⟩,⟨cubeModes.m183987,[input15]⟩,⟨cubeModes.m361134,[input16]⟩,⟨cubeModes.m243036,[input17]⟩,⟨cubeModes.m243036,[input18]⟩,⟨cubeModes.m203670,[input19]⟩,⟨cubeModes.m203670,[input20]⟩,⟨cubeModes.m85572,[input21]⟩,⟨cubeModes.m85572,[input22]⟩,⟨cubeModes.m190548,[input23]⟩,⟨cubeModes.m199296,[input24]⟩,⟨cubeModes.m199296,[input25]⟩,⟨cubeModes.m81198,[input26]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26]

theorem span186660 : cubeModes.m186660.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span68562 : cubeModes.m68562.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span29196 : cubeModes.m29196.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span16074 : cubeModes.m16074.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span11700 : cubeModes.m11700.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span67104 : cubeModes.m67104.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span10242 : cubeModes.m10242.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span79011 : cubeModes.m79011.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span256158 : cubeModes.m256158.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span138060 : cubeModes.m138060.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span98694 : cubeModes.m98694.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span183987 : cubeModes.m183987.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span361134 : cubeModes.m361134.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span243036 : cubeModes.m243036.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span203670 : cubeModes.m203670.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span85572 : cubeModes.m85572.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span190548 : cubeModes.m190548.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span199296 : cubeModes.m199296.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span81198 : cubeModes.m81198.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

end Seven.GateBits.cubeRows7
