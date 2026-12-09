module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows8

def input0 : Chunk := ⟨1,
      wordBlock 24 60 0x97278d972c8d9a92c29a9c169a9c569ac2339b2a5c9b4aca9b5a58a34d18a85d13a950f1aa31aaab450bab478aab48c2ab4d0bb830e6b83c26b91ce6b950f1b990eeba30eebb540bc19a66c438d6c43ae6c4514bc4668dc5a0a8c5a2a5c5a6a8c630eec636b0c6b6b0cc5153cc5361cc540bcc5813ccc216cce15ccec23305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m81198.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 40 0x72c953ab258db86225c592e6cc381604e89d09533312346e2da5412e954435942e3697944dad6151ad615b28c15b48c2605b0b76b816874aca9693849743829ac2339b4acaa06ca5a9119cbb240dbb540bc03656c4668dc4c0eacde22529aae153478a72c173745813869d54ab219db8640dc590eecc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m41832.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab2c19ab6569abac19abaf19abc169abc569abcd69b0acaa863a5ac5d54ad5173af540baf5544b0654bb15173b3554bb83816b83c26b83cd6b83ce6b9105cb91233b91426b9145cb91c66b91ce6c0c89dc45ae6c5a341c5aae6c5d0eec863a5cc5b0bccc313ccc713cd8302cdc302d46225d4678dd48794d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 5 0x94ea9d972c81988656988c2e988cee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m186174.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0x9b3acaa9619dab4382ab4d18ac5d13ad5d61af540bb830e6b83656b83816b83c26b83c66b83ce6b91070b910e6b91466b91470b91670b9181db91c26bb140dc19a66c4554bc45ae1c5a6a5c5a8c1c5aae1c9e3a5cc4226cc514bcc5153cc5161cc5613ccc216ccc42eccc816cccb18d1e384d4678dd4e19dd5e225d5e38405589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 5 0x972c8d9a9cd69abc169abc569b1aca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m186174.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0xb83ce6b880eeb8846eb9081db9105cb9145cb91c26b91c66b91ce6ba00f1ba046eba30eeba30f1ba346ebb1444c0c89dc452e6c458d6c5a2e6c5a541c5a881c5d0eec63171c6368dcc514bcc5616cc5754cc812accc153ccc32accc613ccc713ccc753ccc813cd015ccd515ccdc225cdc302cdd226ce0333cec173cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 13 0x988cd6988cee991233991a5c999226999ae69a96569abac19abc169abc569abcd69b0acab83c26⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m68076.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 60 0x999a669a9c169a9cd69ab2c29aba709abad69abc569b1acaab478aab4d0bab4d18b830e6b83816b83c26b83cd6b83ce6b9145cba30eeba342ebb140dc0ca58c4a15cc5a361c5a681c5a6a5c5a6a8c5aae1cc4226cc5153cc5213cc5361cc540bcc5613cc5713cc5753cc5813ccc153ccc32accc616ccc816cccb18cd517305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 1 0x999226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m68076.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 60 0xa8650ba8658da9619dab450bab48c2ab519cb83226b838d6b83c66b83cd6b910e6b91233b9145cb91c66b91ce6bb240dc0c313c0c89dc1906ec19644c1a66ec1a6a5c1a881c1aa66c1e302c43161c432a5c432e6c43361c450e6c4b0eec4d0eec5a2e6cc514bcc5713cc574bcc5b0bcc8616cc8754ccc153ccc21dccc713cda2263506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13b8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 8 0x9abac19b4acaa3489da34d0ba35444a83ce6a85d13a863a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m28710.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 60 0xa863a5a950f1ab44caab450bab4582ab4d0bb83816b9181db91c26b91ce6bb540bc0c318c19a66c1a128c1a681c1a6a5c1a6a8c1a881c430e6c43acac4514bc4554bc456a1c45ae1c4e15cc5a161c5a2a5c5a6a5c5aae1cc5153cc5361cc5613cc5753ccc216ccc318ccc32accc42eccc616cccb18cce15ccdc302cde22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 8 0x9b5a58a34c98a34d0ba34d18a83d0aa85d13a8618da86194⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m28710.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 37 0x352a1d59bc2e59bcee72d15372dd53976a1d989c2eab618dab678dc0966ec5b0e608b8d61163a512554b36a6b152678d604b0b72517376a881a02ca5a9619dbb1444c01656c4b0eecdc30205289d0a433310946e29bae63526b14e4d2a624b0b86dd53989a5ca12ca5ab619dc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m15588.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 60 0x9abad69abaf19abc569abcd6ab40caab44c2ab44caab454bab4d02ad0d61ad5173af540baf554bb0654bb1519cb35444b83ce6b880eeb9105cb9115cb9145cb91c66ba30f1c19644c1a681c2c333c45154c45794c5a361c5a3a5c6368dc863a5c8e0eacc570bcc5713cc5794ccc32ace0233d05656d0e1aad46225d48794d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 7 0x8f4302972b9d972c81972c8d988d2a9a9d549abac1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m237204.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 60 0x972b9d972c8d9ab3309aba709abad69abc169abc569abcd6aa31aaab454bab4d02ab4d0bad5173af540bb06d54b1119db910e6b9115cb9141dba30eeba342ec430cac45361c45753c5a161c5a6a5c5a6a8c630eec6b6b0c8678dc8c0eeccc153ccc32acd5233cec173d06794d0e19dd0e654d1e384d46225d4678dd4e19d05589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x972a0d972a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m237204.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 37 0x5ab8d671115c74e81d77281d85aae185ad6195eca5991a5c991ae6999226a0cd2aa1aca5a8c0eaa8e19daa30eeb990eeba342eba346ec226b1c620f1c62171cd5233cec173cec2330438d604554b10554b1063a5619a6661a881719a66a29444a2cd13aacd13c34302c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m119106.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0x9b4acaa32541a32c8da34c9da34d0ba35444a83ce6a8658daa30eeaa30f1ab44caab454bab4d02b83ca5b9045cb90d61ba30f1ba346ec0668dc0c1aac0c32ac1a3a5c1a681c1e302c226b1c29333c433a5c45754c4815cc4e0eac6368dc6b0f1cc5656cc5713cc574bcc822ecc8794cd015ccd5333cda226cde302cec173cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc815c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m79740.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 60 0xaa3d2aab44caab450bab458aab4d0bb83c26b9115cb91c26b91c66b9946eba30eeba342ebb2444bb540bc0c0eec1906ec1a644c2268dc226b1c2c302c2c670c430d6c43226c4378ac4668dc5a3a5c5a6a5c5a6a8c620f1c6b6b0cc514bcc5153cc5361cc560bcc5713ccc153ccc1aaccc713cd9226cde225cec173cec23305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 7 0x972b9da3254ba32d18a34058a34098a950f1aa31aa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m79740.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0xa83d61a860caa8658db1515cb1519cb35444b830d6b83ce6b9105cb9115cb9145cb91c26b91c66b91ce6c0c19dc0c32ac0c713c19384c1a3a5c1a666c43361c45154c452e6c45794c4b0eec5a341c5a3a5c5a6a5c5d0eec8e0eac8e19dc9e382cc574bcc5754cc8616ccc12accc313d1e1aad463a5d48794d5e1aad5e2253506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 3 0xa4554ba72541a7554b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m184716.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 60 0xb35541b830cab83466b834cab83c26b83c66b910e6b9145cb91470b91c26b91c66bb140dc0c318c1a668c1a6a5c1a6a8c4514bc452e1c456a1c5a0a8c5a161c5a6a5c8c1aac8e794c9e3a5cc5153cc560bcc5713cc574bccc1aaccc22eccc318ccc616cdc226d06654d191aad1e384d1e3a5d4678dd4e794d5e225d5e38405589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 5 0x9abc16a7554bb1119db15173b15d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m184716.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 60 0xab454bab4d02b83ca5b83ce6b880eeb9115cb9145cb91c26b91ce6ba00f1ba046eba30eeba30f1bb040dbb1444bb340dc0c19dc0c32ac19384c19644c2268dc2c333c45154c452e6c4b0eec4d0eec4d15cc55173c5a2a5c5a3a5c63171c6b171c6b6b1cc5713cc5754cc8794ccc613ccc713ccc753cd515ccd5333ce0333cec173cec3023506b135a42e4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 6 0xa8358da83d61a8ed2aa9619daa30eeab319d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m66618.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 60 0xaa30eeab44caab454bab4d02ab4d0bb8140db830e6b834cab83c16b83c66b9115cb9141db9145cb91466b91c26ba30eeba342ec0c1aac1a068c1a681c29330c29670c430cac43226c452e1c456a1c4574bc4a15cc5a2a5c5a361c5a3a5c5a6a5c62173c6b6b0cc4226cc560bcc574bccc153ccc1aaccc616ccc753cd5233cec30205589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5c0c656c19302 ++
      wordBlock 24 3 0xa34098a8cd13a8e19d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m66618.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 57 0xa864caab454bab4d0bb9115cb9145cb91ce6bb1444c03656c0668dc0c09dc0c32ac0c713c1906ec190eec19384c1a3a5c1a6a5c1c302c1e302c43161c432e6c43361c452e6c45754c45794c4b0eec4d15cc5a2a5c5a361cc5313cc574bcc8794ccc12accc1aaccc213ccc713ccc753cd8302cde225cde3023506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m27252.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 60 0xa8640dab44caab4d0bb830d6b834cab9145cb91c26b950f1bb540bc0c1aac0c318c193a5c1966ec196a8c1a068c1a328c1a681c1a6a5c1a6a8c430cac430d6c43226c4378ac45161c452e1c45361c456a1c4e15cc5a0a8c5a2e1c5a6a5cc5153cc5161cc5313cc560bcc5713ccc153ccc32accc616ccc753cda225cde22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 1 0xa86194⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m27252.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 38 0x72d95397639d976a1d976b9d989216989c2ea12c9dab658dc0966ec5b226c5b2e604a89d06554b08b8d612146e12554b604b0b62a881701a6684dd53a02ca5a84d13bb1444c01656c1c302c4268d05289d0a433310946e29bae63526b14e4d2a53678d72d173989a5ca12ca5ab619dc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m14130.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d02ab4d0bb830e6b838d6b83ce6b90ca5b910e6b91173b91233b91426b9145cb91466b91c66bb140bc0c89dc190eec19384c1a3a5c1a66ec1a6a5c1a881c1aa66c43361c4514bc452e6c4574bc45794c5a2e6c5a541c5a681c5a8c1c5aae6c5d0eecc5216cc554bcc5754cc5b0bcc8794ccc153ccc213ccc313cd82263506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 9 0x9ab6569abac19abad6a3289da83d61a863a5a8654bab319dab48c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m9756.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 60 0xab48c2ab4d18b830cab830d6b83226b83466b83816b83c16b83cd6b9105cb910e6b9181db91c26c0c318c0ca58c191aac1946ec1a3a5c1a644c450e1c4514bc456a1c4574bc45ae1c4a15cc5a0a8c5a384c5a544c5a6a5c5a8c1c5aae1cc5161cc5213cc5361cc540bcc5613cc5713ccc1aaccc22eccc313ccc42eccc616cdc22605589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656 ++
      wordBlock 24 3 0xa34881a9619dab44ca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m9756.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 37 0x87234194ea1d972281972a1d972b9d9a9cd69abc16a3209da3450ba83cd6a8658dab44cab83c16b9105cc1906ec4574bc5a2e1cc570bcc574bccc12accc75306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a32481a3248da86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m79254.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m81198,[input0]⟩,⟨cubeModes.m41832,[input1]⟩,⟨cubeModes.m186174,[input2]⟩,⟨cubeModes.m186174,[input3]⟩,⟨cubeModes.m68076,[input4]⟩,⟨cubeModes.m68076,[input5]⟩,⟨cubeModes.m28710,[input6]⟩,⟨cubeModes.m28710,[input7]⟩,⟨cubeModes.m15588,[input8]⟩,⟨cubeModes.m237204,[input9]⟩,⟨cubeModes.m237204,[input10]⟩,⟨cubeModes.m119106,[input11]⟩,⟨cubeModes.m79740,[input12]⟩,⟨cubeModes.m79740,[input13]⟩,⟨cubeModes.m184716,[input14]⟩,⟨cubeModes.m184716,[input15]⟩,⟨cubeModes.m66618,[input16]⟩,⟨cubeModes.m66618,[input17]⟩,⟨cubeModes.m27252,[input18]⟩,⟨cubeModes.m27252,[input19]⟩,⟨cubeModes.m14130,[input20]⟩,⟨cubeModes.m9756,[input21]⟩,⟨cubeModes.m9756,[input22]⟩,⟨cubeModes.m79254,[input23]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23]

theorem span81198 : cubeModes.m81198.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span41832 : cubeModes.m41832.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span186174 : cubeModes.m186174.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span68076 : cubeModes.m68076.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span28710 : cubeModes.m28710.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span15588 : cubeModes.m15588.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span237204 : cubeModes.m237204.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span119106 : cubeModes.m119106.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span79740 : cubeModes.m79740.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span184716 : cubeModes.m184716.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span66618 : cubeModes.m66618.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span27252 : cubeModes.m27252.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span14130 : cubeModes.m14130.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span9756 : cubeModes.m9756.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span79254 : cubeModes.m79254.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

end Seven.GateBits.cubeRows8
