module

public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows5

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0xcd0226cd0233cd0333cd515ccd5173cd5233cd5333cd9226cda226cde225cde302ce0173ce0233ce0333cec173cec302cec333d05656d05794d063a5d0678dd0e19dd0e1aad19384d1e1aad1e382d1e3a5d46225d463a5d4668dd4678dd4819dd481aad48794d4e19dd4e1aad5a226d5a3a5d5e1aad5e225d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb91c66b91ce6b990eeb9942eb99444b9946eba00f1ba040dba046eba30eeba30f1ba342eba346ebb240dbb440dbb540bbb5444c1e302c2268dc226b1c2c333c4574bc4e0eac55173c5a2a5c5a2e6c5a341c5a361c5a68dc5a6b1c626b1c63171c6368dc636b1c6b171c6b6b1c8678dc8e0eac8e19dc8e1aac9e0eac9e1aac9e302c9e382c9e3a5cc570bcc5754cc812acc8616cc8713cc8754ccc12accc233ccc302ccc333ccc613ccc713ccc753cd015ccd0173 ++
      wordBlock 24 58 0x96c233972a9d972b9d972ca5974382988233988cee991ae6999226999a66999ae69a9ae69a9c169a9cd69ab2269ab2c19abae69abc569abcd69b4acaa8ed2aaa30f1ab44c2ab44caab450bab458dab4d13ab4d2aac5d13ac5d54ad0173ad0d61ad5173af440daf454baf515caf540baf5544af554bb0654bb06d53b15173b1519cb3515cb35444b35544b3554bb8346eb83ce6b8842eb8846eb9005cb90c66b90ce6b910eeb9142eb9146eb91c26⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m256212.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 60 0xccc12accc233ccc302ccc616ccc713cce15ccd5173cd5233cd5333cd9226cd9302cda225cde225cec173cec233cec302cec333d063a5d06654d0678dd06794d0e15cd0e19dd0e654d0e794d191aad19384d193a5d1e384d1e3a5d463a5d4668dd4678dd46794d4e19dd4e794d5a225d5a384d5a3a5d5e225d5e384d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb83c26b83c56b83c66b83cd6b83ce6b8540bb9105cb91444b9146eb91c26b91c66b950f1b990eeb9942eb99444b9946eba30eeba342eba346ebb240dbb2444bb440bbb540bc19656c1968dc226b1c296b0c430eec436b0c45753c4668dc4c0eec4e15cc55173c556b1c5a2a5c5a344c5a361c5a68dc5a6b1c626b1c630eec636b0c6b6b0c863a5c8678dc86794c8c0eec8c1aac8e19dc8e794c9e384c9e3a5cc5333cc5613cc570bcc5713cc574bcc5753cc6225 ++
      wordBlock 24 30 0x972a1d972ca89ac2339b2a5c9b4a589b4aca9b5a58a8ed28a950f1a9ed28aa3d2aab450bab4582ab4d13ab4d2aac5d61ad5173ad5d61af454baf5541af554bb05d61b06d54b1119db15173b15d61b35541b3554bb8346eb83c16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m256212.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0xb9146eb91c26b91c66b91ce6bb240dbb440bbb540bc0c12ac0c333c1906ec1946ec19a66c1a281c1a6b1c1a881c430eec432e6c438d6c43ae6c45173c4574bc45753c4668dc5a171c5a281c5a2a5c5a2c1c5a2e1c5a341c5a361c5a541c5a68dc5a6b1c5a881c5a8c1c5aae1cc5233cc5333cc540bcc560bcc5613cc570bcc5713cc574bcc5753cc5813cc5b0bcc6225ccc12accc173ccc233ccc302ccc333ccc613ccc713ccc753ccc813cd9226cda225cde225 ++
      wordBlock 24 30 0x9a9cd69abc569abcd69b4acaa34302a34d2aa83cd6a85d13a863a5a8658dab44caab450bab4582ab458aab48c2ab4d13ab4d2ab83226b83816b83c16b83c26b83c56b83c66b83cd6b83ce6b8540bb910eeb91226b9142eb91444⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m22203.check models[7]! input2 = true := by decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0xcc8713cc8754cc8816cc881dccc12accc173ccc302ccc333ccc613ccc713ccc753ccc813ccc81dcd9226cda226cde225cde302d05656d05794d063a5d0678dd0e19dd0e1aad19384d1e1aad1e382d1e3a5d46225d463a5d4668dd4678dd4819dd481aad48794d4e19dd4e1aad5a226d5a3a5d5e1aad5e225d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb9005cb90226b90233b90444b9046eb9081db90c26b90c66b90ce6b9105cb910eeb91226b91233b9142eb91444b9146eb91c26b91c66b91ce6bb240dbb440dbb540bbb5444c0c713c1a46ec4574bc45754c458d6c4e0eac5a171c5a2a5c5a2e6c5a341c5a361c5a541c5a68dc5a6b1c5a881c5a8c1c5aae6c5e0eac8678dc8e0eac8e1aac9e0eac9e1aac9e302c9e382c9e3a5cc540bcc560bcc5616cc5713cc5754cc5816cc5b0bcc6225cc8333cc842ecc8616 ++
      wordBlock 24 50 0x97278d972a8d972ca5974382988ae6988cee9a96569a9cd69ab2269ab6569abae69abc569abcd69b4aca9b5a5ca863a5a864caa9519cab44caab450bab48c2ab4d13ab4d2aac5d13ac5d54ad0d61ad5173af440daf454baf515caf540baf5544af554bb0654bb06d53b1115cb11173b1519cb3515cb35444b35544b3554bb8346eb83656b83816b83c16b83c26b83c66b83ce6b8540b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m199350.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 60 0xcc5b0bcc6225ccc12accc173ccc233ccc333ccc42eccc616ccc713ccc753ccc816cccb18cce15ccd9226cd9302cda225cde225d06654d0678dd06794d0e15cd0e19dd0e654d0e794d191aad19384d193a5d1e384d1e3a5d46225d463a5d4668dd4678dd46794d4e19dd4e794d5a225d5a384d5a3a5d5e225d5e384d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb83816b83c16b83c26b83c66b83cd6b83ce6b8540bb910eeb91226b91444b91670b9181db91c26b91c66b91ce6b950f1bb240dbb2444bb440bbb540bc1906ec1946ec1968dc196b0c1a068c1a68dc1a6b1c436b0c45173c45ae1c4668dc4c0eec4e15cc5a0a8c5a281c5a2a5c5a344c5a361c5a544c5a68dc5a6b1c5a881c5aae1c86794c8c0eec8c1aac8e19dc8e794c9e384c9e3a5cc5233cc5361cc540bcc560bcc5613cc570bcc5713cc574bcc5753cc5813 ++
      wordBlock 24 34 0x972a0d972a1d972a9d972ca89a9ae69a9c169a9cd69abcd69b2a5c9b4aca9b5a58a7215ca86794a86d28a950f1ab41aaab450bab458aab4d13ab4d2aac5d61ad5d61af4541af454baf5541af554bb06d54b1119db15173b15d61b3554bb8346eb834cab83656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m199350.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0xcc574bcc5754cc5816cc5b0bcc812acc8333cc842ecc8616cc8713cc8754cc8816cc881dccc12accc173ccc233ccc302ccc333ccc613ccc713ccc753ccc813ccc81dcd015ccd0173cd0226cd0233cd0333cd515ccd5173cd5233cd5333cd9226cda226cde225cde302ce0173ce0233ce0333cec173cec233cec302cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb90ce6b9105cb91233b9142eb91444b9146eb91c26b91c66b91ce6b990eeb9942eb99444b9946eba00eeba00f1ba040dba046eba30eeba30f1ba342eba346ebb240dbb440dbb540bbb5444c0c333c0c89dc1a06ec1e302c226b1c2c333c452e6c4574bc45754c458d6c45ae6c4815cc4e0eac5a281c5a2a5c5a2e6c5a341c5a361c5a541c5a6b1c5a881c5a8c1c5aae6c5e0eac626b1c630f1c63171c6368dc636b1c6b171c6b6b1cc560bcc5616cc570bcc5713 ++
      wordBlock 24 48 0x97219d972a9d972ca5974382999226999a66999ae69a96569a9ae69a9c169a9cd69ab2269ab6569abae69abc169abc569abcd69b4aca9b5a5ca864caa8658da8678da900f1a9519ca9e0eaa9e1aaa9ed2aaa30f1ab44c2ab44caab4502ab450bab4582ab458dab478dab48c2ab4d13ab4d2aab519cb83816b83ce6b8842eb8846eb90226b90444b9081db90c26b90c66⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m81252.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 60 0xc5a881c5a8c1c5aae1c62173c626b1c630eec636b0c6b6b0cc5233cc5333cc5361cc540bcc560bcc5613cc570bcc5713cc574bcc5753cc5813cc5b0bcc6225ccc12accc173ccc233ccc42eccc616ccc713ccc753ccc816cccb18cce15ccd5173cd5233cd5333cd9226cd9302cda225cde225cec173cec233cec302cec33305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb83816b83c16b83c26b83c66b83cd6b83ce6b8540bb9142eb91444b91670b9181db91c26b91c66b91ce6b950f1b990eeb9942eb99444b9946eba30eeba342eba346ebb240dbb2444bb440bbb540bc0ca58c116b0c1906ec1a281c1a6b1c2268dc226b1c29330c29670c2c333c430eec438d6c43ae6c450f1c452a1c452e1c45361c4574bc45753c45ae1c4668dc4e15cc550f1c55173c556b1c5a0a8c5a173c5a281c5a2a5c5a2e1c5a361c5a544c5a68dc5a6b1 ++
      wordBlock 24 33 0x972a0d972a1d972a9d972ca89a9c169a9cd69abc169abcd69ac2339b2a5c9b4a589b4aca9b5a58a34d2aa83ce6a8658da86794a86d28a8e19da8ed28a950f1a9ed28aa31aaaa3d2aab4118ab4502ab450bab458aab478aab4d13ab4d2ab8342eb834ca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m81252.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 60 0x72c953ab258dc592e609533312346e299ae62d95442da5412e954435942e3697944dad6151ad6152278d53278d59a8c15b281d5b28c15b48c2603a66605b0b703a6672217174381676981676b81676c81386cd53874aca96938496c23396c3829743829ac2339b4acaa05d13a06ca5a85d13a9119cb8540bbb240dbb440bbb540bc03656c0668dc4668dc4c0eacc6225cd9226cda225cde22529aae153478a72c173745813869d54ab219db8640dc590eecc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m41886.check models[7]! input7 = true := by decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 24 60 0xcc5233cc5333cc540bcc560bcc5616cc570bcc5713cc574bcc5754cc5816cc5b0bcc6225cc812acc8302cc8333cc842ecc8616cc8713cc8754cc8816cc881dccc12accc173ccc225ccc233ccc302ccc333ccc613ccc713ccc753ccc813ccc81dccd15ccd8226cd8302cd9226cda226cdc225cdc302cdd226cde225cde3023506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb9146eb91c26b91c66b91ce6b930f1bb040dbb0444bb1444bb240dbb340dbb440dbb540bbb5444c0c09dc0c302c0c333c0c713c0c89dc1906ec19333c1946ec19a66c1a06ec1a46ec1a656c1a68dc1a881c1aa66c1c302c1e302c430f1c43171c432e6c43361c438d6c43ae6c45173c452e6c4574bc45754c458d6c45ae6c4668dc4b0eec4d15cc4e0eac5a171c5a2a5c5a2e6c5a341c5a361c5a541c5a68dc5a6b1c5a881c5a8c1c5aae6c5d0eec5e0eacc4225 ++
      wordBlock 24 29 0x9abc569b4aca9b5a5ca11444a3289da34d13a35444a83ce6a85d13a863a5a864caa8650ba8658da9619dab48c2ab4d2aab519cb83226b83816b83c66b83cd6b83ce6b9081db90c66b90ce6b91226b91233b9142eb91444⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m28764.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 60 0xc5a2e1c5a361c5a544c5a68dc5a6b1c5a881c5a8c1c5aae1cc4226cc5233cc5333cc5361cc540bcc560bcc5613cc570bcc5713cc574bcc5753cc5813cc5b0bcc6225ccc118ccc12accc173ccc226ccc233ccc302ccc333ccc42eccc616ccc713ccc753ccc816cccb18cce15ccd9226cd9302cda225cdc226cdc302cde22505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb9181db91c26b950f1bb140dbb1444bb240dbb2444bb440bbb540bc04656c06654c0c670c0c898c0ca58c0cb18c0e654c1946ec19656c19670c1968dc196b0c19a66c1a068c1a0a8c1a128c1a281c1a2a5c1a333c1a468c1a654c1a670c1a68dc1a6b1c1a881c4268dc430eec432e6c436b0c438d6c43acac43ae6c450f1c45173c452a1c452e1c45361c4554bc456b1c4574bc45753c45ae1c4668dc4a15cc4b0eec4e15cc5a0a8c5a173c5a281c5a2a5c5a2c1 ++
      wordBlock 24 36 0x9b3aca9b5a58a11444a116b0a3450ba34898a34ca8a34d13a34d2aa838d6a85d13a863a5a8658da86d28a950f1a9619dab44caab450bab4582ab458aab48c2ab4d13ab4d2ab8140db83816b83c16b83c26b83c56b83c66b83cd6b83ce6b8540bb9140db9142eb91444b91670⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m28764.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x35a22535a3a535e22535e3a54f440b4f540b51944451946e51954453554b59942e59944459946e5a342e5a346e62268d6226b162965670678d72965672979474668d74678d76268d7626b176278d87288187289d8728c194e81d94e89d97281d97288197289d9a98169a98d69ab8169ab8d6a11a5ca11a66a34b0ba83ae6ab4acaab4b0bb83a66b83ae6b91a5cb91a66b91ae6c0cd13c0cd2ac1aca5c45d53c5aca5c5ad61cc5d13cc5d53cccd13cccd2acccd53 ++
      wordBlock 24 8 0x10e19d11115c11119c1151732d52332d53332ec2332ec333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m24390.check models[7]! input10 = true := by decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0xb9946eba30eeba342eba346ec0c713c1906ec190eec19384c1a3a5c1a68dc1a6b1c2268dc226b1c29656c2c302c2c333c43226c432e6c45173c4574bc45753c55173c5a171c5a2c1c5a2e1c5a341c5a361c5a3a5c5a68dc5a6b1c620f1c62171c6268dc626b1c630eecc5173cc5233cc5333cc560bcc5613cc570bcc5713cc574bcc5753ccc12accc173ccc1aaccc233ccc302ccc333ccc613ccc713ccc753cd5173cd5233cd5333cec173cec233cec302cec333 ++
      wordBlock 24 28 0x9abcd6a11c66a32541a3454ba34d13a34d2aa8cd2aa8e19daa30eeab44c2ab44caab454bab4582ab458aab4d13ab4d2ab830eeb8342eb8346eb83c26b83c66b83ce6b9105cb9115cb91444b91c26b91c66b91ce6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m60111.check models[7]! input11 = true := by decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0xcc5713cc5754cc5794cc8656ccc12accc1aaccc225ccc302ccc333ccc613ccc713ccc753cd515ccd5173cd5233cd5333ce0173ce0233ce0333cec173cec233cec302cec333d05656d063a5d0678dd0e19dd0e1aad1e1aad1e382d1e3a5d46225d463a5d4668dd4678dd48794d4e19dd4e1aad5e1aad5e225d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb83ca5b83ce6b83d61b880eeb8842eb8846eb90ca5b9105cb9115cb91173b9140bb9142eb91444b9146eb91c26b91c66b91ce6b990eeb9942eb99444b9946eba30eeba30f1ba342eba346ec0c333c1a06ec1a6b1c2268dc226b1c452e6c4574bc45794c55173c5a2e6c5a341c5a361c5a3a5c5a68dc5a6b1c630f1c63171c6368dc636b1c6b0f1c6b171c6b6b1c863a5c8678dc8e0eac8e19dc8e1aac9e1aac9e302c9e382c9e3a5cc5173cc5333cc5656cc570b ++
      wordBlock 24 45 0x8f5b0b95eca5972a9d972b8d972b9d972ca5983226988d2a988d54999226999ae69a93339a9d549ab2c19ab2f19aba669abae69abc169abcd6a8e1aaa8ed2aaa30f1ab44caab454bab458dab4d13ab4d2aac540bac5d13ad0d61ad5173af515caf540baf5544af554bb0654bb06d53b15173b1519cb3515cb3519cb35444b35544b3554bb8346e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m237258.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 60 0xcc560bcc5613cc570bcc5713cc574bcc5753ccc12accc173ccc1aaccc233ccc302ccc333ccc616ccc713ccc753cd5173cd5233cd5333cec173cec233cec302cec333d06654d0678dd06794d0e15cd0e19dd0e654d0e794d191aad1e384d1e3a5d46225d463a5d4668dd4678dd46794d4e19dd4e794d5e225d5e384d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xaf554bb05d61b06d54b15173b15d61b35541b3554bb830eeb8346eb834cab83c26b83c66b83cd6b83ce6b9105cb910eeb9115cb9142eb91444b9146eb91c26b91c66b91ca5b91ce6b9942eb99444b9946eba30eeba342eba346ec22670c226b1c2c333c452a1c452e1c45361c4574bc45753c55173c556b1c5a173c5a2e1c5a361c5a3a5c5a68dc5a6b1c62173c630eec636b0c6b6b0c863a5c8678dc86794c8e19dc8e794c9e384c9e3a5cc5173cc5333cc5361 ++
      wordBlock 24 14 0x972a5c972ca89aba669abc169abcd6aa31aaaa3d2aab454bab4582ab458aab4d13ab4d2aac5d13af540b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m237258.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0x95e22595e3a595eca5991226991a5c991a66991ae6999226999a66999ae6a0cd2aa1946ea1aca5a8c0eaa8c1aaa8cd13a8cd2aa8e19daa30eeb990eeb9942eb9946eba30eeba342eba346ec2268dc226b1c29656c2c333c55173c620f1c62171c6268dc626b1c630eecd5173cd5233cd5333cec173cec233cec302cec3330438d604554b0838d60863a510554b1063a5619a6661a881719a6675a881a29444a2cd13aacd13ba9444c3268dc34302c7268dcf4302 ++
      wordBlock 24 7 0x5ab6565ab8d671115c71119c74e81d74e89d85ad61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m119160.check models[7]! input14 = true := by decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 24 60 0xcc5656cc570bcc5713cc5754cc5794cc812acc8302cc8333cc8616cc8656cc8713cc8754cc8794ccc12accc173ccc1aaccc233ccc302ccc333ccc613ccc713ccc753cd015ccd0173cd0226cd0233cd0333cd515ccd5173cd5233cd5333cd9226cda226cde225cde302ce0173ce0233ce0333cec173cec233cec302cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xba30f1ba342eba346ebb240dbb440dbb540bbb5444c0c333c0c713c1906ec190eec19384c19656c1a06ec1a0eec1a3a5c1a656c1a6b1c1e302c2268dc226b1c29656c2c302c2c333c43171c4378dc45173c45226c452e6c4574bc45754c45794c4815cc4c0eac4e0eac5515cc55173c5a171c5a226c5a341c5a361c5a3a5c5a68dc5a6b1c5e0eac620f1c62171c6268dc626b1c630eec630f1c63171c6368dc636b1c6b0f1c6b171c6b6b1cc515ccc5173cc5333 ++
      wordBlock 24 43 0xa11c66a32541a32ca5a3409da3419da34ca5a35444a86d53a900f1a9519caa30eeaa30f1ab40eaab44c2ab44caab450bab454bab458dab4d13ab4d2aab519cb830eeb8346eb83c66b83ca5b8846eb9005cb90444b90c66b90ca5b90d61b9105cb9115cb91173b91444b91c66b91ce6ba00eeba00f1ba040dba042eba046eba30ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m79794.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 60 0xc5a68dc5a6b1c620f1c62173c6268dc626b1c630eec636b0c6b6b0cc5173cc5233cc5333cc5361cc560bcc5613cc570bcc5713cc574bcc5753cc6225ccc12accc173ccc1aaccc233ccc302ccc333ccc616ccc656ccc713ccc753cce15ccd5173cd5233cd5333cd9226cd9302cda225cde225cec173cec233cec302cec33305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb9146eb91c26b91c66b91ca5b91ce6b950f1b9946eba30eeba342eba346ebb240dbb2444bb440bbb540bc0c333c0c6b1c11670c190eec193a5c19656c1968dc1a068c1a128c1a654c1a670c1a6b1c22333c226b1c2c302c2c333c2c670c2c6b1c430eec43226c432e6c436b0c4378ac450f1c45173c452e1c45361c456b1c4574bc45753c4668dc4c0eec4e15cc550f1c55173c556b1c5a0a8c5a173c5a225c5a2a5c5a2c1c5a2e1c5a344c5a361c5a384c5a3a5 ++
      wordBlock 24 24 0x9b4a58a86d54a8ed28a950f1aa31aaaa3d2aab454bab4582ab458aab4d13ab4d2ab830eeb8346eb834cab83c16b83c26b83c66b83cd6b83ce6b8540bb9105cb9115cb9142eb91444⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m79794.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 60 0xcc574bcc5754cc5794cc81aacc8302cc8333cc8656cc8713cc8754cc8794ccc12accc173ccc1aaccc225ccc233ccc302ccc333ccc613ccc713ccc753cd015ccd0173cd0226cd0233cd0333cd515ccd5173cd5226cd5233cd5333cd8226cd8302cdc225cdc302cdd226ce0173ce0233ce0333cec173cec233cec302cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xba342eba346ebb040dbb0444bb140bbb1444bb340dc0c302c11333c1906ec190eec19333c19384c19656c1a3a5c1a656c1a68dc1c302c2268dc226b1c29656c2c302c2c333c43171c4378dc45226c452e6c4574bc45794c4a0eec4b0eec4d0eec4d15cc5515cc55173c5a2a5c5a341c5a361c5a3a5c5a68dc5a6b1c5d0eec62171c6268dc626b1c630eec630f1c63171c6368dc636b1c6b0f1c6b171c6b6b1cc4225cc515ccc5173cc5333cc5656cc570bcc5713 ++
      wordBlock 24 37 0xa3246ea32541a3454ba8cd2aa8e19da8e1aaa8ed13a9419da9619daa30eeaa30f1ab319dab454bab458dab4d13ab4d2ab8346eb83ca5b83d61b880eeb8846eb9005cb90ca5b90ce6b90d61b9105cb9115cb91173b91444b91c66b91ce6ba00eeba00f1ba046eba30eeba30f1ba340d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m66672.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 60 0xc5a344c5a361c5a384c5a3a5c5a68dc5a6b1c620f1c62173c6268dc626b1c630eec636b0c6b6b0cc4226cc5173cc5233cc5333cc5361cc560bcc5613cc570bcc5713cc574bcc5753ccc12accc173ccc1aaccc233ccc302ccc333ccc616ccc713ccc753cd5173cd5233cd5333cdc226cdc302cec173cec233cec302cec33305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb83c26b83c56b83c66b83cd6b83ce6b9105cb910eeb9142eb91444b9146eb91c26b91c66b91ca5b91ce6ba30eeba342eba346ebb140dbb1444c11330c11670c191aac1968dc1a068c1a3a5c1a654c1a670c1a68dc1a6b1c22333c22670c226b1c29330c29670c296b0c2c333c2c670c2c6b1c43226c432e6c436b0c4378ac450f1c452a1c452e1c45361c456b1c4574bc45753c4a15cc4b0eec550f1c55173c556b1c5a0a8c5a173c5a225c5a2a5c5a2c1c5a2e1 ++
      wordBlock 24 27 0x9abcd69b3acaa34541a34ca8a34d13a8640da86d54a8ed28a940f1a9619da9ed28aa30eeaa31aaaa3d2aab440bab44caab4541ab454bab4582ab458aab4d13ab4d2ab8140db830eeb8346eb834cab83c16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m66672.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 60 0xcc5616cc570bcc5713cc574bcc5754cc5794cc5816cc5b0bcc842ecc8656cc8794ccc12accc19dccc1aaccc233ccc302ccc333ccc613ccc713ccc753ccc813ccc81dd05656d05794d063a5d0678dd0e19dd0e1aad1e1aad1e382d1e3a5d46225d463a5d4668dd4678dd48794d4e19dd4e1aad5e1aad5e225d5e382d5e3a53506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb83c56b83c66b83ca5b83cd6b83ce6b83d61b9081db90ca5b90d61b9105cb9115cb91173b91226b91233b9142eb91444b9146eb91c26b91c66b91ce6c0c0eac0c12ac0c713c1a3a5c1a46ec1a68dc1a6b1c1a881c4515cc452e6c4554bc4574bc45794c458d6c45ae6c5a0f1c5a171c5a2e6c5a341c5a361c5a3a5c5a541c5a68dc5a6b1c5a881c5a8c1c5aae6c863a5c8678dc8e0eac8e1aac9e0eac9e1aac9e302c9e382c9e3a5cc515ccc5173cc5333cc554b ++
      wordBlock 24 52 0x972b8d972b9d972ca5988656988ae6988cee988d2a988d549a94449a9d139ab0f19ab2c19ab2f19ab6569aba669abae69abc169abc569abcd6a34d2aa863a5a8658da86d53ab44caab450bab454bab458dab48c2ab4d13ab4d2aac540bac5d13ad0d61ad5173af515caf540baf5544af554bb0654bb06d53b1519cb3515cb3519cb35444b35544b3554bb830f1b8346eb83656b83816b838d6b83c26⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m180396.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 60 0xcc5361cc540bcc554bcc5613cc5713cc574bcc5753cc5813cc5b0bccc118ccc12accc173ccc1aaccc226ccc233ccc302ccc333ccc42eccc616ccc713ccc753ccc816cccb18d06654d0678dd06794d0e15cd0e19dd0e654d0e794d191aad1e384d1e3a5d46225d4668dd4678dd46794d4e19dd4e794d5e225d5e384d5e3a505589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xaf554bb15173b15d61b3554bb830eeb8342eb8346eb838d6b83c26b83c66b83ce6b9105cb91070b910eeb9140db9142eb91444b9146eb91670b9181db91c26b91c66b91ca5b91ce6c0c713c190eec19a66c1a068c1a3a5c430eec45173c456b1c4574bc45753c45ae1c5a0a8c5a281c5a2a5c5a2c1c5a344c5a361c5a384c5a3a5c5a544c5a68dc5a6b1c5a8c1c5aae1c863a5c8678dc86794c8c0eec8c1aac8e19dc8e794c9e384c9e3a5cc5173cc5233cc5333 ++
      wordBlock 24 20 0x972a0d972a5c972b18972ca89ab6569abae69abc169abc569abcd6ab4502ab450bab454bab458aab478aab4d13ab4d2aac5d13ad5d61af540baf5541⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m180396.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 60 0xc636b1c6b0f1c6b171c6b6b1cc5173cc5333cc540bcc560bcc5616cc5656cc570bcc5713cc574bcc5754cc5794cc5816cc5b0bcc842ecc8656cc8794ccc12accc19dccc1aaccc225ccc302ccc333ccc613ccc713ccc753ccc813ccc81dcd515ccd5173cd5233cd5333ce0173ce0233ce0333cec173cec233cec302cec3333506b135a42e4e0d2a4f481d705a667291737468137601aa988a5c9a9233a86d13ab419db8340db900f1c4368dc5a0eecc5226cc815c ++
      wordBlock 24 60 0xb83ca5b83cd6b83ce6b83d61b880eeb8842eb8846eb9081db90ca5b90d61b9105cb91173b91226b91233b9140bb9142eb91444b9146eb91c26b91c66b91ce6b990eeb9942eb99444b9946eba30eeba30f1ba342eba346ec0c333c1a06ec1a0eec1a3a5c1a6b1c1a881c1aa66c226b1c2c333c4515cc45226c452e6c4574bc45794c458d6c45ae6c55173c5a171c5a281c5a2a5c5a341c5a361c5a3a5c5a541c5a6b1c5a881c5a8c1c5aae6c630f1c63171c6368d ++
      wordBlock 24 45 0x875b0b97219d972a9d972b9d972ca5983226988a1d988d54999226999ae69a94449a9d139ab0f19ab2c19ab2f19ab6569aba669abae69abc169abc569abcd6a3419da3468da34d13a864caa8658da8678da86d53a8ed2aa9e0eaa9e1aaa9ed2aaa30f1ab44c2ab44caab4502ab450bab454bab4582ab458dab478dab48c2ab4d13ab4d2ab8346e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m62298.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 60 0xc5a8c1c5aae1c620f1c62173c630eec636b0c6b6b0cc5173cc5233cc5333cc5361cc540bcc554bcc560bcc5613cc570bcc5713cc574bcc5753cc5813cc5b0bccc118ccc12accc173ccc1aaccc226ccc233ccc302ccc333ccc42eccc616ccc713ccc753ccc816cccb18cd5173cd5233cd5333cec173cec233cec302cec33305589806254b08c8d60a333010e4681113a52d5b182ec5415998c25a3670622b0b62c88194eca8972384a11ca5a32444c0c656c19302 ++
      wordBlock 24 60 0xb83816b838d6b83c26b83c66b83cd6b83ce6b9105cb91070b910eeb9115cb9140db9142eb91444b91670b9181db91c26b91c66b91ca5b91ce6b990eeb9942eb99444b9946eba30eeba342eba346ec0ca58c0cb18c1a068c1a384c1a654c1a670c2c302c2c333c430eec450f1c45173c452a1c452e1c45361c456b1c4574bc45753c45ae1c550f1c55173c556b1c5a0a8c5a0f1c5a173c5a281c5a2a5c5a2e1c5a361c5a384c5a3a5c5a544c5a68dc5a6b1c5a881 ++
      wordBlock 24 36 0x95e3a5972a5c972b9d972ca8991ae6999a669a9d549ab6569aba669abaca9abae69abc169abc569abcd6a86794a86d54a9ed28aa30eeaa31aaaa3d2aab4118ab41aaab4502ab450bab4541ab454bab458aab478aab48c2ab4d13ab4d2ab830eeb83226b8342eb8346eb834ca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m62298.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m256212,[input0]⟩,⟨cubeModes.m256212,[input1]⟩,⟨cubeModes.m22203,[input2]⟩,⟨cubeModes.m199350,[input3]⟩,⟨cubeModes.m199350,[input4]⟩,⟨cubeModes.m81252,[input5]⟩,⟨cubeModes.m81252,[input6]⟩,⟨cubeModes.m41886,[input7]⟩,⟨cubeModes.m28764,[input8]⟩,⟨cubeModes.m28764,[input9]⟩,⟨cubeModes.m24390,[input10]⟩,⟨cubeModes.m60111,[input11]⟩,⟨cubeModes.m237258,[input12]⟩,⟨cubeModes.m237258,[input13]⟩,⟨cubeModes.m119160,[input14]⟩,⟨cubeModes.m79794,[input15]⟩,⟨cubeModes.m79794,[input16]⟩,⟨cubeModes.m66672,[input17]⟩,⟨cubeModes.m66672,[input18]⟩,⟨cubeModes.m180396,[input19]⟩,⟨cubeModes.m180396,[input20]⟩,⟨cubeModes.m62298,[input21]⟩,⟨cubeModes.m62298,[input22]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22]

theorem span256212 : cubeModes.m256212.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span22203 : cubeModes.m22203.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span199350 : cubeModes.m199350.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span81252 : cubeModes.m81252.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span41886 : cubeModes.m41886.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span28764 : cubeModes.m28764.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span24390 : cubeModes.m24390.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span60111 : cubeModes.m60111.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span237258 : cubeModes.m237258.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span119160 : cubeModes.m119160.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span79794 : cubeModes.m79794.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span66672 : cubeModes.m66672.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span180396 : cubeModes.m180396.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span62298 : cubeModes.m62298.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

end Seven.GateBits.cubeRows5
