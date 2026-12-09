module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible12Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible12Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x991b36a880f1035223446b0a0f142e286a52a4a6715852d9c5b44c81991a332a6838d119ace36986d8cdc61da2405681d10aca24644e88d8d30726154d9c9b453a8a81d5056a40d48d2943532aad8d6d140a981e5087a111c233848d09d2254c4ce8d9d2d3260acce29b2a687931acc2b ++
      wordBlock 15 60 0x88dc5b18cd51a1336666e111ae26264cdc9d054992d8589e32d0e606cc9d99844688a4696f1306a6214c89999a344c6e71079222b46068d0d1ba260d4de29dc5489a99a56b8b40d689ad1a5b5503a60acc1ac84cd0d0e1ba441e888d123626344e98d0b1a36354ca4694cd29d25ae4c13 ++
      wordBlock 15 2 0xc4ea333⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible12Modes.m1092.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 15 60 0x286a5214a4415852b185a20b6716f22e106078c88191a341c688cd819d953b5880ad03a223544c08d8d30726464ca09981338271050bca44148d2b4c56c6b1416882d4c5b2ab6b2015c22b848d0a8216342e286c70e8a36746f2969930566304ca099513654ad61a1e503d08d61794a1e ++
      wordBlock 15 54 0xc58189831508d4d3954c5c330466a8d099ae63b0a80391ae26265a89111223a4c6829505610b6b1a3336b86e50dce215c42c68879115a3434744985936b27084e649e8940729025334b1a210ac2c285ad0dd221ac54c95cd2d7260ecc5098d9353080f102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible12Modes.m1092.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 15 60 0x2b0a5a20b7917082e985e30bd117ac303c6440dac9b8c373476b101aa159448c983930aa6604d9c9bc9388275150a0a179488291a5698b3456a62d615b44b6b200f40358153098216342e28745121626746d195332b2a5794ce299d336b0b1a9795374498d533a274c503ca11a1794cd1 ++
      wordBlock 15 47 0x62c0c541ab14e55109662e1425302c60b8cd51b84463498993a0a7445211085a278948d29d26a64d651b0a3b288879399280e505ca4095b0c15984e10b0a20f442e886b111a2634b6198d93584a07142e286a5214a5494ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible12Modes.m1092.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 15 60 0x95c32d2e6364d4c290a52a4aa615852b185a20b6716f22e105e88c0f190332206468d119a8836307654ed62235448c89d130726604ce09c41415a85e5206a4694a1a95156b2ad8d6282d955b59091a13042e288571216254c6ce8de52a825accc1598c132a0a1595ac503ca56611ac2f2 ++
      wordBlock 15 48 0x35629caa62e1782330466a8d4c234446b89cc16942d44898313c652c4ab0958331a0ac215a52dac5cc0c1598d1341668ccd4c9ad13b4a88791d126164e64a0394a0a94b5334ad2d612ada5842b0b0a16b4374886b153236b4a98⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible12Modes.m1092.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 15 60 0x2a1054acb6896f22f185eb0c81991034466a20d819b0836206d64db19b8c3b58807901aa1594c1c985537927955056a141481a9105286a5455a62c6c59a2b5856d1401e815310ae24444a9899d1b46511caa095952b8a5794b4c99c533a66d6142b2a0658d4d8d1ba24c6a9d314acccd1 ++
      wordBlock 15 50 0xd58a1a54e5511a2237447098b862a4dc226254c4c9c2a206c42388c113c652e4c549984508cad2982b35327651306a7324ec29eb148c29415296b3a606740f182b3107a21ac446898d31b2650ccca9ac24078a0f1435290a5220a5494ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible12Modes.m1092.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 15 60 0x291052a4a84190332206654d071a8836066c20d881b1836c66e30eca9da2405681d113a2363502aa07541aa8505206a44148d2951532aa9815a62b5956c6b08d6d1403581e508ce1234274858d0d8e215c48895412d665b1cc15984732166714da22856540cd0f29595857287a5674c2b ++
      wordBlock 15 60 0x29405504d731af136666e11113235c5016a0355a1ad85898313c65284c0b981b330a6a591a228465204a74981d306a6214cc2999a34666a64d501b9c443c88ad119a30346e8a5054a5a99a583ab40d689ad435b55033a133437489032b1a5734af1982730766754daa203c40d488d11ac ++
      wordBlock 15 4 0x3562ae722344470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible12Modes.m1092.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 15 60 0x690ad2a5c8d39857334e879d233a5e74cce9d1da63d957b45417a83650d1a1d344ae8d65246a4e95216a6354e9ad9d5b46c81dc2bba07744ee95dd95bb45807b05ae0f2c26585330ba6246c6879217254e6b5cda3a40f48d6b4cd6c6c1d18d63885732b41d2879511aa99d82a70ace363 ++
      wordBlock 15 50 0x1cb9bd4bab3b5e971776ad660a8c159852b9537315415a885510ba9c35637050e0a5c2178b9b1aa689d62c6e275ca1bd637b554656a375585ade35e56e755daac19d88cf1636333cde39dc75676b5c6056c17985ab1596334c68993a3446⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible12Modes.m1092.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 15 60 0x7234e669d0f3a4674cce9d1da63b637718f181ecad01ea057417a83651aca48d498293a52f2a6075112a3a5485a9115422ad656ceade55c42c88591ab8a17657095e14cc2b985d311ae246c4c18a8315ae31ac6658dd3242e488ce11a44348d6b4cd6c6c1d18d63846b8c18a17181e688 ++
      wordBlock 15 53 0x3d4462a756771776ad67314f1a287354b5ae055cc314c6354ca89ad0d833314c62b8c58d9cab4a878a0f2a1ed2d0d6a1dd444e899d2e2a9515616ac656d6ae11633ac6b5902c19d8b1b17166b0cdadab3b581eb5c6056ce89a4435ac703ce141c2f3910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible12Modes.m1092.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨17,
      wordBlock 15 60 0x60bcc2d58acb24664c0ce89a42b4a970a0e179c4439107234e669d3a3b4c76b2f689ed6501ea06b417a86750d1a1e3491a93052f2a90b531aa74d6ceade55c42c8d5dacc133891b13062a0c5e58c0b1996485cce99ad73ba6910d235ad335acb0a9708cee8aa675cd1c1538567344674c ++
      wordBlock 15 54 0x1ea2316162e2c635c0b38687314f531ea8bd617b195386b815730af59742b0776298c585ab2b568eb0ad6e8c0b9833306e634ae159c383b617b2946569815310a63550baa3754eeab0b5c22bcad902b8a980bb046e0f1c2e389c316362e2d111a40b5b0b01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible12Modes.m1092.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 15 60 0x6744d221a54b5ac703ce179c40b8997152e40dc8d39597334ed65db1bc607b2af6b29305274a5e550aea3a5485a91153a6a84552bab595b3ab795710b08d6346c88591abb2b88d71236260c4e98ad7179631ac6658dd324464a9ca999b3b4acea88d6b3ad8dc233a88aa077183142e710 ++
      wordBlock 15 60 0x72e2e5ceace559dc5d58bb9c0b38b07314f111e343d8ca8175162a70d702ae615e8b112e328c6a9aa0754c6b516758e1c1ca1b9517304ea61e283ca87b4b4ccaa60d518ab0b5632b305670adad5c22c7962a5c5518b1b1716344cab3983b40f6899d2a3aa835886b18d696c91993a3285⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible12Modes.m1092.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 15 60 0x632ad119a42b4886952e141c40b8887206e565dacbb9a7b44f6b281ad05ea19d4346874d0f1a8c15216a4454e9aa1154aeb6756d1ade56442e365d1abb4576b300f6035c13382d7242e674cd9d9b473ba6903d221a5675446b1ad699ad675b1b0a974c0ea22a2354ceaa077347054e74c ++
      wordBlock 15 60 0xd584e5cf505b1716a56e1a1ca0bb847888f531eb0d4e1aa615c0abd160a5c1ddaa0754c6acad5c5abcb5996b51605cc19983730b1633ac695a15b46070b0e461ca1b95174b0ee29eca5195a8e1542eac2d795b2317653046e0b1c19d8347078e881d231aa835846b10603cc17984cb0b5 ++
      wordBlock 15 1 0x6ac1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible12Modes.m1092.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨24,
      wordBlock 15 60 0x72b2e615ccd3a4674bcea81db1bb8c7b45407a815d035a0bd41b2867512ba359491a93a5460a91152a6a74d508aa57640ec8d5d13bb2b807b015e0b5c1e584af0a6615cc2c785d31236274c6878dd324464a9d10ba44348d6959d511ad335acb0746358e215ccaba60a1e5446aa81e303 ++
      wordBlock 15 50 0x1ea5b8687314f08dec2d18ca33b5386a986153c6a9aa0754c39437ac7435a87550eea22746568d154c1aa17546304ee0cec4678b1b195e35cc6e7952f2b1e8a9d1a3aa83567303560bcc2d58cd31a2648cd221a54b8507132e2a5c88391a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible12Modes.m1092.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 15 60 0x44e88d8d30726114e2a9e5540ea82b506aa355481a91a5286a6555a72c155834b0a968aada25b5700d2054c21e845908ce121c24684c709d21634429890d123a254c4ce8da31bd6531cb4c96bd2d8e60acc2a98c7358e6d14da328525414b8a9a1e374698d53a72c635ac7287a5474cd5 ++
      wordBlock 15 23 0x6898dc5a756523b304e6729435290c5238ac2974e30346468cca9a0c34386a38d819b5e40e8857911a2246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible12Modes.m1093.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨1,
      wordBlock 15 60 0x2d9c5cc8ba7181e32346830d0e1a34351c6b38da61b5e3a2a765500f202b406881d10af22354486898d1b1a646528ca5395a62b5e56c6b1b16cac21a844508ae121c263858d0b561b1c42c890b2832531ca86990a50b0b191a1e374698c93a7281a503ca57a11a423585eb287a6164cd5 ++
      wordBlock 15 36 0x3354b61623a148d30646218d131a9e37166e4d116234346bc985931527324eac9d9948129565a0b0d9a1ba44f5954d2d726064c25999b339480f11ab286850d4ac2968e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible12Modes.m1093.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨3,
      wordBlock 15 60 0x2d9c5b44b8297322f446068c0f191a34186888d191b4c406a857911926114e2a9e554a3294e5844b1b16a62da2805303d610f42c68853123a26746ce8dab1bd65064a349699304660ccc2228525414b1a171536346e8931a26354ce89d313a7281a503ca1194af2c29846530b2654ccd1 ++
      wordBlock 15 30 0xc77182e29d253d4c19188634428d99311290252aca9d204740d584cd131626344cd89eb2d726064c6c99333384a1a9486291c52a4a671585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible12Modes.m1093.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨7,
      wordBlock 15 60 0x96973072662cccd99ca5030a1a94852952568cb4716ce2f446068c81991a34466c0cecaa234446a89d1323291a5286a5194a72b63582ab45610d422284e90b1616ac42b890b12a63674a63990a50b0a8195ab2c646864dd1a6324e9ca06940f284652bcb0b211a423585eb28666164cd5 ++
      wordBlock 15 37 0x16c65b0b2d0ca8e9832310c644ccd59a3137066e2cdc99d0544588999182a6164c549d193ab276650a6a44d4ab29935334a90d62a436686e910d2221c4f58a991a1a550caf1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible12Modes.m1093.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨8,
      wordBlock 15 60 0x291c5338aa715832b465b38b7a981932066830d111b4c406a857930726d54e2a9e55414a82b51a2a40d4a1ac1a5844b1b1668c01e805302a607ac42b890d133a37aca0c94652a665a64b639833308a6d114292a065414ad5979534326c68dd11ba34c6899d13a6274e5032a10e614ccd1 ++
      wordBlock 15 28 0x89ca9886218c46b89e2664ccd59a114e649d593b328735226a52d4a9c08e886b111a262c4cd89eb303260a4c2198d9326480f141e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible12Modes.m1093.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨10,
      wordBlock 15 60 0x34686a38d671b5e3b44768ced5a034406a81d10af223444e88d8d4192905522aa4694caaa63569cad795b1ac1a5854b4556caada25b5700b207ac21e8467090e131c2c686c710a6215ca0c95a32d3260d4c22990b358e6d114292b566864dd1a8195034a10e11a42869433287a5474cd5 ++
      wordBlock 15 35 0x8d58d99a80b501b29ccd4f1b8b445888cd181a34646bca44d4a5ab5c56ccb44e20cc44395432b9a578cc1399ca4468a5495832b466064c0d190532346654d061a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible12Modes.m1093.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨14,
      wordBlock 15 60 0x235850b8a42954e2b0a5b38b83170e32346654d071a1c344668d0d461ace3698765501a207442bc88d1131a3634c1c9e55415a8555234a655531ab4e56bd007a015c034815903ca10f422b8467090e123426385090d8e26746ce94392d7a6314c6399c5358ca831a1e4e9ca10d6b1c234 ++
      wordBlock 15 48 0x313a8d508d2942634266a70ec2c6c698b45234ad2982b310a6614d131a33362c8571115a30646868d7938b27564ecca04d419a9025296ad720af434386bd0dd22174445891b153a342c74e95ad304e62acc6b991a407881a111e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible12Modes.m1093.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : AlphaIrreducible12Modes.m1092.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11)))))

theorem span1093 : AlphaIrreducible12Modes.m1093.Ranked models[1]! AlphaPrefixes.p311 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p311) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p311) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p311) input14 (by decide +kernel) h14))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p311) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18))))


end Seven.GateBits.AlphaIrreducible12Rows0
