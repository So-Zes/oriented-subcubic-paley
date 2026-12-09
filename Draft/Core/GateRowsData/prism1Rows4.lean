module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows4

def input0 : Chunk := ⟨0,
      wordBlock 18 26 0x29840c8a034509d5d483cd2af391eb8868a395750d14563cd915d68575eb1c8298633aeb06bb20f3062a8231c2abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m424.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 40 0x3957558f36ac71c1ae7ac722a718ceba8d14a46baa0f3af2aac1aec1a2b115dc83cf40f3d19c756712ad70ab614f6a946ca700b9c033876526b5ca3652a01da80cee41dc4077102e062a8231c111c4aaf351eba1d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m6688.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 39 0x346114c50688a31aa91d1c563cda15d7ac722a718ceba91aeaf2ab10f3d03cf56712ad84b56135bc53daa51b2968ca700b9d8338765253949ad72a033b9077101dcc8b818aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m2314.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 37 0xe55d563cda15d74c5233ae959c691aea72aae88ac83cf3461d03ccab6135bc53daa51ea968ca62d85c033760ce1d949ad728d94a8076e41dc1b2b102ecc8b818aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m370.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 27 0x32073d4b50031401184088a21a28e55d4345158f364575ab1c7ac720a618a9c633aeaf2aac1aed03cf5671062a8231c111c4aaf351eb98b14875770661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m208.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 20 0x72529da31969cea431a9686ec1cc1987121ccd8a8131c122a8a55d2daa8daf34deb948f35b47213ae9b576ec8a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m154.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 36 0x9664268439a56aea8bcf18b3c6559685c6aeaa9cf1d1d074742a7311abaa21cc60a810ae044742073101cc40ae2cab8d2d44d685651d61d29c62a71d29d631961ce694aaa8c6aba1ba8731c1cc73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m9238.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 33 0xa21c28a714431514c5c6ae71cba182a861aaaa73aaacf1c5dc74741d1d0a9cc46ae084744073102b8b2ae34b5135a159475c62a71d29d631961ce694aaa8c6aba1ba8731c1cc73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m7780.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 37 0x1862171829c72ea2852aa21aaaceea9cc302b1c14c71771c6a074742a7311ab9c431a8873182a042b8111d081cc211d102b8b2ae34b5135a159475874a718a9d631961ce694aa2e86aa31ba8730cd4c70733c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m3406.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 60 0x76641e9587a871eb19831961cac873522a738f19652f094d7a5672995226a8b9ae666baba302a8c14a30728c2ca33529c2ca8196a08ba83d6a11ead6a2c08bb16a2e51db9622e5a8c18ab0716c1d2b1065c41d710aec445b115ec63432065ccb2332d4ccb8332f0ccd834632d4b5352f0d58c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 7 0x169ab6ac65c1ab710c5c54876541d958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m9076.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 18 60 0x76569d9627664de81a7a52a1c62948d2528694b52536695e4664459a8726acca30328c2aa30d290aea81cea0a6a8476a21cad0a6b5a1b10c6e505b9476e591b9686e5a9ba06ae883c182b0711c2b331073c42bb111dc606b182ac887322f4ccb3332d4ccbd33306ccd9b3429d01cf5234d4bd0aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 8 0x66569a1666a8d1c0ae704b9c431748d1d94a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m9076.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 33 0x46ae161cc651d31ab8c74a473511d1d51cb9911d660a9c14a710c5d8317a529ea1c82e861c6a8a9ce52739ad2a8c14a3686a0b3ad686c0aeb10c706d4c4177221ccc8ab462ad4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m1057.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x7a871eb19871aa1cd4876a21dab8ae8652d494d425370959ca65589a8666a1c9aa2e6b489ad2a6b5ea36869c2ca8072a09ea82cea0f5a8686b5a1ad6a2bc2ab02aec1abb10c6e51dba22f060ac199706d0c40ab106bc42bb111ec634320f5ccb8332ecccd834075d03d74632d19cb52d4d4bc018ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 6 0x702b9c1ab761cdd9907a529e958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m7618.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x7a871eb01871761d93876a63d629490a524594b5252f494e4e6a839ad2a8d93a42ba9193a806aa01ca8476b429ad686bc84b10c6e41cb9116e483b9232e505ba06b0622c1b3706d4c1d9b101ac40ab105dc4477182ac81cf2234cc9173262ccabb3306d01cf40cdd18ab4631d48d352d4d4bd0aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 9 0x1c034702b9c12e710c5d87376405d9067664de94a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m7618.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x7ac660ba18457a1c6a876423c65949ce535894dc256729ad2a6b5e9ae2e6b999ae866baba30b28c8ba36828da1a46ae9c1ca82cea1a1ad686b5a8b022ec1abb10c6c5a8b922ee598c182b062ac199706d4c4067101cc41d710d4c63432065c83d7221cccb8332f0d01cf462ad18cb52d4d4bc018ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 7 0x688b70529d94876561e9487a529ea1c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m3244.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 18 60 0x82e861c5d8764e33668f58a539395e466b5a9ae868c14a30d28da1a464ea01aa80c6a083a829aa21cad0a6b5a9b02bac431b9232e5a1ba06ae883c182b061ac18870629c1b371029c4117105dc41cf10d4c606b182ac81cf221ccc8ab3234cc90f3262ccb3332d4cd0a740cdd18c752d4d4bd0aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 6 0x748d1d83176445d94a7a569eb01⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m3244.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 44 0x2f2b8d6b3363513d2e5ac75ab1d71529eb1d88e8633a1959ce654a9a9769caea8e86b42aba07318d4d19cf5231062b8191d089cc231d111cc44ae2d2b8d6d44f685691d700c5c14a760c652739ad2a8da1a8072a031a8686e41cc1b53102ac4353322a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m1786.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 34 0x817440b3104b98621a28530c0a074742a7311ab9c431a8873182a0447420730847440ae2cab8d2d44d685651d61d29c62a718c5c74a961ce694aa2e86aa1caae870cd4c70731c2ac73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1Modes.m2758.check models[5]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 34 0x28a71453171cb9d731861aaaab3baa731c5dcf1a81d1d0a9cc46ae710c6a21cc60a810ae04474207308474b2ae34b5135a159475874a718c5d631961ce694aa2e86aa1cba8730cd4c70ab3c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1Modes.m1300.check models[5]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 47 0x3466a062b8231d111ccaa9c2aacd472e51cc5d873870aa1c5d94b52a073b9477105dc447732ae0cab8651d21d28c6ae31d290cd4473511d1d64475982a68475aa1c6a8c5e94a7a8720ba18ae869c1ca70aab5a1af0aac0aeb10c72073c88734073d18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1Modes.m7456.check models[5]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 34 0x7a52a0ba18ae8690aea70aaa01ca80c6c0aeb10c7101cc40ab2073cc8ab4073d18ab4631d4b50c54a4635158d466071ab1d7a071eb1d88e8633a1a72bab42aaf2bac42ac88c74673d48c75673⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1Modes.m1624.check models[5]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 47 0x32a73d19a81d1d0a9cc46ae2aa70b4ae51cc5691d760c61c5d949cee41ccc8a890ae27351bc2a901cc32ae161cc651d21d28c74a41e850cd447475911d660a9a11d6a871e94a7a8720ba18352a2a738ae8690aea7072b5a1af0aac0aec81cf221cd01cf462ad4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1Modes.m1138.check models[5]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 40 0xcccb8d6864f4166a43b9067322c05474287310ab8aa1c2aa70aab32ae84b5a1518c5472e51cc5474a628518a2163529c0ae704ba1c2a871761c6a8735252d4a16868c0aa3052a073a82cea11dc0b53060ac1887105dc447732ae⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1Modes.m6835.check models[5]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 53 0xb4655a22d8acc70335c0f594c1a53169ac066b19a358aa15ea859ae558c1e471193c46af33a8070a82a31281ccd8734cab940ae74b52874aba52b35a12a870aba1358c53c2a518c5694a701cdc0ae870aa1cd49a8728cd4a81cea11db947710aec447732ae060a8221c110c4aa7351ab98ad48747707a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1Modes.m13396.check models[5]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x7022dc116704d5c1ab71521ca2c76541d9588457a11ab870721c5d871aa1cd494bc2535e94dc256729a8726ba19aeae87a1a302a8c2ca31968cd4a8196a09ea83d6a1aba8e82ac32b822ee4c8b9622e5a8c0b23060ac18870672c1c5b106bc43d71116c447b115ec5867182ac634332f0cd19418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 10 0x4f3953cf551cc5474a5a64169a05a6ad6b1962a2d8ba1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1Modes.m9022.check models[5]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 18 60 0x5a10d695a5ab318a1c628858ba163529c0ae70419c10d710a5c431748d1d94a7664e1193871761c62871aa1cd494a1a52d494bd25c45991166acc9aea68591a30aaa073a829aa0aea8872a234b9646e5a1ba06b02ccc188b0631c1d9b1053c417710aec4477181ac60ab3045ccb3332d4ccd9b34292abd0d6864f41547a962c466a43a32330662 ++
      wordBlock 18 8 0x2aa70b50535c44d74a51c19472e51cc54cf4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1Modes.m9022.check models[5]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 60 0x74c59d831761cdd9168457a1c2c871aa1cd4876a21dab949ce5370959ca635e995626a199ad2a6b589ae2e6b99a168687a1a302a8c14a33528da0a8072a032a8196a09ea83d6a11da8e82e08bb922ee519b9476e88bc182b06d4c1c5b1019c40b3105dc41af10d4c44773265ccabb32e8cd19418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 10 0x4cea146f551ea1698b62d298ba1702b9c1ab71521ca2c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1Modes.m7564.check models[5]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 18 60 0x76509d9938464e1b938716a1c5d871aa1cd4876461d9394916528494a1a52f494e4e564295e4664459ae0e8591a1e868c14a3686a01aa8072a031a81cea0a6a82cea21ca88d2ac1cb9072e505b9606e81aba20f02ccc182b0622c1b370766c414f10d4c4477181ac60ab3262cca133366cd0a4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 14 0x4cc194cf45a4196983628858b6263589c031710a5c43174419d23474c19d901⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1Modes.m7564.check models[5]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 60 0x728b1d11676521d950765621bab871761c6a875625272949ce527594d5a535e959ca5c759ad2a6b589ae2e6b999aeae8c14a30ca8c8ba3682a032a822ea09ea82cea1a1a86aeac32b822ee48bb9686e5a8c0b43060ac18ab0665c1b531019c40ab10d4c43d71619c63433065ccba332f0cd19418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 14 0x59c7969195a6ad8a1c628b18b1662d298b60704b9c13570529c15e710c5c548⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1Modes.m3190.check models[5]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 18 60 0x700c5c03470529c429710c5ca3474419d83176445d96286e4e1ba9871aa1d919490a5245949ce536694e4e5791971166ba1a3686a01aa8072a031a829aa21ca88d2ac34b820ee41cb920ee48cb9646e5a1ba06ae883c40731029c414f105dc606b182acc8ab3245cc98b32ccccb5332f4cd0a4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 7 0x453135d294ccd5a41569065a4756983⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1Modes.m3190.check models[5]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m424,[input0]⟩,⟨prism1Modes.m6688,[input1]⟩,⟨prism1Modes.m2314,[input2]⟩,⟨prism1Modes.m370,[input3]⟩,⟨prism1Modes.m208,[input4]⟩,⟨prism1Modes.m154,[input5]⟩,⟨prism1Modes.m9238,[input6]⟩,⟨prism1Modes.m7780,[input7]⟩,⟨prism1Modes.m3406,[input8]⟩,⟨prism1Modes.m9076,[input9]⟩,⟨prism1Modes.m9076,[input10]⟩,⟨prism1Modes.m1057,[input11]⟩,⟨prism1Modes.m7618,[input12]⟩,⟨prism1Modes.m7618,[input13]⟩,⟨prism1Modes.m3244,[input14]⟩,⟨prism1Modes.m3244,[input15]⟩,⟨prism1Modes.m1786,[input16]⟩,⟨prism1Modes.m2758,[input17]⟩,⟨prism1Modes.m1300,[input18]⟩,⟨prism1Modes.m7456,[input19]⟩,⟨prism1Modes.m1624,[input20]⟩,⟨prism1Modes.m1138,[input21]⟩,⟨prism1Modes.m6835,[input22]⟩,⟨prism1Modes.m13396,[input23]⟩,⟨prism1Modes.m9022,[input24]⟩,⟨prism1Modes.m9022,[input25]⟩,⟨prism1Modes.m7564,[input26]⟩,⟨prism1Modes.m7564,[input27]⟩,⟨prism1Modes.m3190,[input28]⟩,⟨prism1Modes.m3190,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span424 : prism1Modes.m424.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span6688 : prism1Modes.m6688.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span2314 : prism1Modes.m2314.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span370 : prism1Modes.m370.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span208 : prism1Modes.m208.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span154 : prism1Modes.m154.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span9238 : prism1Modes.m9238.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span7780 : prism1Modes.m7780.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span3406 : prism1Modes.m3406.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span9076 : prism1Modes.m9076.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span1057 : prism1Modes.m1057.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span7618 : prism1Modes.m7618.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span3244 : prism1Modes.m3244.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span1786 : prism1Modes.m1786.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span2758 : prism1Modes.m2758.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span1300 : prism1Modes.m1300.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7456 : prism1Modes.m7456.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span1624 : prism1Modes.m1624.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span1138 : prism1Modes.m1138.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6835 : prism1Modes.m6835.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span13396 : prism1Modes.m13396.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span9022 : prism1Modes.m9022.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span7564 : prism1Modes.m7564.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span3190 : prism1Modes.m3190.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.prism1Rows4
