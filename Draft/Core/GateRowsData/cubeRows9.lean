module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows9

def input0 : Chunk := ⟨0,
      wordBlock 24 38 0x53574b7620b194ea9d94eb9d972a1d9abc16a3209dab44c2ab450bab458ab83c56b9105cc0c12ac1906ec1a2a5c4574bc5a361cc570bcc5713cc574bccc61306248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a3248da86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m184230.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 31 0x972a1d9a9cd69abc169abc56a3209dab44caab458ab83c56b9105cb91ce6c1906ec5a2e1c5a341cc570bccc12accc71306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a32481a86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m66132.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 34 0x705953746aa594ea1d94eb9d9a9cd69abc16a3209da3450ba8658dab458ac0c12ac1906ec1a2a5c432e6c5a281c5a2c1c5a361cc560bcc574bccc713ccc75306248d08c9131112662ab6d635a4814f490251eda5705b4b875b4b9a9244a86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m26766.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 23 0xab658dc01266c5b2e606248d0a433329bae62ab6d63526b135a4814e4d2a4f490251eda553678d62c913705b4b72d17386dd53875b4b989a5ca12ca5a32481ab619dc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m13644.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 38 0x6ab8d68343028b4b0b8ecd538f43028f4b0b8f5b0ba45d53a7554bad5173af554bb15173c863a5c8c1aac8e19dc9e3a5d063a5d0678dd0e19dd19384d4e19d25a54125aae14b478a4b48c26c58136c5b0b6ec1736ec813929384929d54b4640db46ca5b7219db7240dd83656d990eed99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m374094.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0x9a94449a9ad69ab0f19ab6569b4acaa1146ea43d61a838d6ab418dac554baf454baf515caf554bb0654bb06d53b1119cb35544b8346eb838d6b90466b9081db910eeb91233c0c313c0c333c19a66c1a6a5c1a6b1c45173c4554bc5a6a5c5a8c1c5aae6c9e382cc5b0bcc842eccc313d05794d1e382d463a5d4e19dd5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 4 0x875d44972c8d972c9d988ae6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m199134.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 59 0x94e79496c38297278d9a9ad69abae69b2a5c9b4a589b5a58a55d61a8619da86d28a950f1ab418aab4d13ac5d53b3554bb838d6b9181db950f1bb2444bb440bbb540bc0cb18c43ae6c45173c4e15cc5a68dc5a6a5c5a6a8c5aae1c863a5cc5153cc554bccc333cce15ccd9302cda225d0e794d191aad1e3a5d4678d05589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m199134.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 30 0x8e19d11119c11517329e3a52d53332ec30235a3a54f454b53554b59944459946e5a346e62268d6226b170678d72979474678d76278d86b8d687289d94e89d972881a11a5ca11a66a34b0bab4b0bb83ae6c0cd2ac1aca5c45d53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m24174.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 43 0xa34d2aa55173a72541a7554bab41aaab4d02ab4d0bab4d13af554bb0554bb05d53b1119cb15173b830d6b8342eb8346eb910e6b910eeb9115cb91426b9145cc0c302c0c32ac19644c19656c19666c1a6a5c430d6c430e6c4514bc45153c5a3a5c5a681c5a68dc5a6a5c8678dc9e3a5cc5153ccc213d463a5d4668dd4e19dd5e225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m177993.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 38 0x66b8d6683ae66a30ee6ac8c28acd138b4b0b8ec2338f4302a55173a72541ad5173b1119cb15173b3554bc8c0eac8e19dc9e3a5d0678dd0e19dd1938425a54125aae14b478a4b48c26c58136c5b0b6ec1736ec813929384929d54b4640db46ca5b7219db7240dd83226d83656d990eed99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m355140.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x999226999ae69a9d139ab2169aba569abac19abad6aa30f1ab4d0bac540bad0d61af554bb15173b1519cb3519cb35444b8346eb880eeb90d61b9145cba30f1ba346ec1a6a5c2c302c450eec45154c4515cc45794c5a3a5c5a681c630eec63171c6368dc636b1c8e19dc9e382cc5333ccc313ccc32acd5333cec173d48794d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 5 0x95eca5972c81972c8d972ca5988d2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m237042.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0x972ca5999a669ab3029aba589abad6a8e19daa31aaab454bab4d13ac554bac5d13af554bb06d54b3554bb830d6b830e6b830eeb910e6b9115cb990eeba30eeba342ec45153c45161c45173c456a1c556b1c5a6b1c630eec6b6b0c8678dccc153ccc22ecec173cec233cec302d0678dd0e794d191aad4668dd4e19dd5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x972b18972c8d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m237042.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d13b0654bb06d53b1119cb35444b830d6b8346eb83ca5b90466b910e6b910eeb9142eb91466c0c32ac0c333c19333c19666c1a656c1a68dc1e302c45173c45794c5a681c5e0eac8378dc9e0eac9e302cc514bcc515ccc5333ccc302cde225d19384d1e1aad1e3a5d46225d4668dd4819dd48794d4e19dd4e1aad5a3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 2 0xa7554ba9519c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m197676.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 60 0xb3554bb830cab83466b8540bb910e6b9115cb91470b91ca5bb240dc0c333c193a5c196a8c1a6a8c430d6c43226c4378ac45161c456a1c5a6b1c863a5c8678dc8c0eec8e794c9e3a5cc5153cc5161cc5173ccc153ccc1aaccc302ccc318cd9226cd9302cde225d0e15cd0e654d191aad4668dd4e19dd4e794d5a225d5e38405589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 5 0xa55173ab4d2ab1119db15d61b35541⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m197676.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0xb8140bb830d6b830f1b8346eb910e6b91426b9142eb91433b91444b91466bb1444c0c19dc0c302c0c313c0c333c1966ec1a6a5c433a5c4514bc4515cc45794c5a681c5a68dc5d0eec863a5c8678dc8c1aac9e1aac9e302c9e382cc514bcc5333cc8333ccc313cdc302d19384d1e1aad1e3a5d463a5d4e1aad5a3a5d5e1aad5e225d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13b8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 12 0x9aba669abae6a55173a7554ba930f1ab319dab4d13af554bb05d54b0654bb1519cb35544⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m184554.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 60 0xab4d13ab4d2ab15d61b3554bb8140db830cab8342eb910e6b9141db9142eb91444bb140dc196a5c1a644c1a668c1a670c1a68dc430e6c45173c456a1c4b0eec5a3a5c5a681c5a68dc8378ac8e794c9e3a5cc4226cc5153cc5161cc5173ccc22eccc233ccc313ccc318d06794d0e15cd0e794d1e384d4678dd4e19dd5e22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0xa45d61a75541⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m184554.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 60 0x9abac19abae6a1146ea34d13a8654bab40eaab4302ad0d61af5544af554bb1519cb3554bb830f1b8346eb83816b838d6b90ca5b91233b91466c0c333c19333c1a656c1a681c1a881c433a5c4554bc45794c5a171c5a541c5a881c5aae6c8678dc9e302cc5173cc5b0bccc233ccc32ad05794d1e1aad1e3a5d463a5d5e1aad5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 8 0x972c8d972c9d98842e988ae6988d2a9a9d139a9d549ab216⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m180180.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 60 0x9ab6709aba589aba709abad69abae6ab48c2ab4d0bab4d18ac5d13ad5d61af554bb1119db15173b3554bb830e6b8346eb83816b910eeb91466b91470c4554bc45ae1c5a544c5a681c5a68dc5a6a5c5a8c1c5aae1c863a5c8678dc8c1aacc5161cc540bcc5b0bccc153ccc302d06794d0e19dd1e384d463a5d4668dd4e794d5e22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c19302 ++
      wordBlock 24 2 0x972c8d9ab302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m180180.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 60 0x972c81972c8d98821d988d2a999226999a669ab6569abac1a34d13a8654baa30f1ab4302ab454bab4d13b830e6b83d61b880eeb8846eb9081db91426b9145cc0c302c0c313c0c32ac0c333c11333c1a881c2268dc45226c4554bc45794c5515cc5a171c5a6b1cc5333cc5b0bccc19dccc225ce0173ce0233cec173cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 3 0x77289d95eca597239d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m62082.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 52 0x95eca5972b18972c8d999a669a9d549ab2169ab3029ab6709abae6a8e19daa31aaab4d18b830cab830e6b83816b990eeb99444ba342ec4378ac450f1c45153c45ae1c5a173c5a225c5a384c62173c630eecc5161cc5813ccc226ccc233ccc42ecec233cec30205589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m62082.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 60 0xab40caab48c2ab4d13ab519cb8346eb838d6b90466b9081db910e6b91433b91466bb240dbb440dbb540bc0c32ac0c333c190eec19333c19384c19666c19a66c1a6b1c1a881c43171c45226c4554bc45794c45ae6c4815cc5a171c5a226c5a6b1c5e0eacc5333cc5656cc5b0bcc6225cc8313cc842eccc153ccc173ccc233cde3023506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dcc5226cc815c ++
      wordBlock 24 7 0xa1145ca3289da32c81a32c8da86d0ba86d2aa9519c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m22716.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 60 0xa1145ca34d2aa8619da8640da86d54a950f1ab440bab48c2ab4d13b830e6b838d6b8540bb91466b9146eb91670b91ca5bb240dbb2444bb540bc0cb18c0e654c191aac19a66c438d6c43ae6c4668dc4e15cc5a0f1c5a544c5a68dc5a6a5cc5153cc5233cc5313cc6225ccc153ccc1aaccc233ccc302ccc656cd9226cda22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 2 0x9b4aca9b5a58⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m22716.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 60 0xa34d13a83d61a9419dab319dab48c2b8140bb8346eb838d6b83ca5b90466b910e6b910eeb91233b91426b91433b9145cc0a656c0c19dc0c313c0c32ac19333c1966ec1a0eec1a3a5c1a881c43161c45173c45226c4554bc45794c45ae6c5a3a5c5a68dc5d0eecc4225cc5233cc5b0bcc8333cc8794ccc173ccc233ccc302ccc81dcdd2263506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13b8340dc4368dc5a0eecc5226cc815c ++
      wordBlock 24 6 0x9aba669b0acaa11444a3246ea32c8da34d02⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m9594.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 60 0xb8140db830cab83226b83466b83816b910e6b910eeb91444b91470b9181db91ca5c0a654c0cb18c191aac19a66c1a328c1a384c1a3a5c1a444c1a644c4378ac43ae6c45153c456a1c45ae1c5a68dc5a6b1c5a881c5aae1cc4226cc5161cc5173cc540bcc5b0bccc1aaccc226ccc233ccc302ccc656ccc816cccb18cdc22605589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 9 0x9b1acaa34d02a34d13a83d0aa940f1ab440bab4541ab4d18ab4d2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m9594.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 34 0x35aae14f478a51eca56220f17298167298d6875b0b9a9d54a1115ca3219da3454ba8640dab440bab454bc0c1aac190eec19384c5a225c5a3a506346e08e89d11533335a5414f48c262c813705b0b7621719a9384a3440ba86ca5b9119cc1a225c43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m178722.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 30 0xa342e10e81d11523335aae14f478a6220f162c8c27298d69a9d54a1115ca32541ab454bc0c1aac19384c5a3a506346e08e89d11533335a5414f48c262c813705b0b7621719a9384a3440ba86ca5b9119cc1a225c43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m60624.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 32 0x35aae14f478a51eca56220f162c17362c8c27298167298d67620f1875b0b9a9d54a1115cab440bab454bb9115cc0c1aac1938406346e08e89d11533335a5414f48c262c813705b0b7621719a9384a3240da86ca5b9119cc19226c43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m21258.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 37 0x5523306240d08c8130a342e10e81d11122635aae14f478a51eca56220f16298d662c1737058137298d6875b0b9a9d54a1115ca3219da3454ba8640dab454bc190eec1a3a5c43226c5a3a506346e08e89d11533335a5414f48c2705b0b7621719a9384a86ca5b9119cc43656ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m8136.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 35 0x7ab8d6834b0b8ac3338ccd2a8ccd538ec2338ecd138f4302a72541ac5d53ad5173af554bb1119cb15173c863a5c8c0ead19384d4678dd5e22525a54125aae14b478a4b48c26c5b0b6ec1736ec813929384929d54b4640db46ca5b7219db7240dd83226d83656d99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m354654.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 60 0x9abad69abc569abcd6ab4d13ac5d54ad0d61ad5173af515caf5544af554bb35544b3554bb880eeb9105cb9145cb91c26b91c66b91ce6ba30eeba346ec2c333c436b1c4515cc45754c63171c6368dc6b6b1c9e382cc5333cc570bcc5754ccc302ccc32accc613ccc713d0678dd463a5d48794d5e1aad5e225d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 6 0x988cee999226999ae69ab2169ab2c19ab2f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m236556.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m184230,[input0]⟩,⟨cubeModes.m66132,[input1]⟩,⟨cubeModes.m26766,[input2]⟩,⟨cubeModes.m13644,[input3]⟩,⟨cubeModes.m374094,[input4]⟩,⟨cubeModes.m199134,[input5]⟩,⟨cubeModes.m199134,[input6]⟩,⟨cubeModes.m24174,[input7]⟩,⟨cubeModes.m177993,[input8]⟩,⟨cubeModes.m355140,[input9]⟩,⟨cubeModes.m237042,[input10]⟩,⟨cubeModes.m237042,[input11]⟩,⟨cubeModes.m197676,[input12]⟩,⟨cubeModes.m197676,[input13]⟩,⟨cubeModes.m184554,[input14]⟩,⟨cubeModes.m184554,[input15]⟩,⟨cubeModes.m180180,[input16]⟩,⟨cubeModes.m180180,[input17]⟩,⟨cubeModes.m62082,[input18]⟩,⟨cubeModes.m62082,[input19]⟩,⟨cubeModes.m22716,[input20]⟩,⟨cubeModes.m22716,[input21]⟩,⟨cubeModes.m9594,[input22]⟩,⟨cubeModes.m9594,[input23]⟩,⟨cubeModes.m178722,[input24]⟩,⟨cubeModes.m60624,[input25]⟩,⟨cubeModes.m21258,[input26]⟩,⟨cubeModes.m8136,[input27]⟩,⟨cubeModes.m354654,[input28]⟩,⟨cubeModes.m236556,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span184230 : cubeModes.m184230.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span66132 : cubeModes.m66132.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span26766 : cubeModes.m26766.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span13644 : cubeModes.m13644.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span374094 : cubeModes.m374094.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span199134 : cubeModes.m199134.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span24174 : cubeModes.m24174.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span177993 : cubeModes.m177993.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span355140 : cubeModes.m355140.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span237042 : cubeModes.m237042.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span197676 : cubeModes.m197676.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span184554 : cubeModes.m184554.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span180180 : cubeModes.m180180.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span62082 : cubeModes.m62082.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span22716 : cubeModes.m22716.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span9594 : cubeModes.m9594.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span178722 : cubeModes.m178722.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span60624 : cubeModes.m60624.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span21258 : cubeModes.m21258.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span8136 : cubeModes.m8136.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span354654 : cubeModes.m354654.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span236556 : cubeModes.m236556.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows9
