module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible11Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible11Rows13

def input0 : Chunk := ⟨144,
      wordBlock 18 60 0x2a677270825e48c1aa318d9195b489812676500cd4b4bc456f14a8c9a234a8826c80a1b5475ad26484a017116bc4c834690254a0961631cc0c78a3282ccb0b4595918164614118564617928584b097209dc82d722a0c8ac32330d05cf42b0d0cc346b0d1c23470ad1cc89b182ac60c42b4607926704a0754670530af17102ac80c7b251923416b ++
      wordBlock 18 5 0x9992449991a6026c8ca19d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible11Modes.m2532.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨145,
      wordBlock 18 60 0x521431a98c9dd32898caa632aa0caa874b0b25e4899102a878aba4440b9181b499d128404b191403352d2f14a8c5c4b215cc9a272749cad874689d1c4b4a8826c812d69505ad4a48c62432b2026e70c40b3142cc52831cc8c78a4595118504616127714a1631754c9ac72771d04cf4173d0ccf437326c60ab18310ad29592ac80c7b2475b3416b ++
      wordBlock 18 10 0x28673234426e891266481d94276c92231b2026899106e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible11Modes.m2532.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨146,
      wordBlock 18 60 0x53140979227440a5ad2a074aba4310b4c7924606d1c2d4718126744ad652d64500cd47495206f111ac446f115bc4c031364c52a31712c856f2364c9a272749cad674280d1a27474929014a7b42b48128055200f116bc4c80952831420c52831cc8c78a32c28cb8a471511c6c49dc54c68c827722a5c9ac74133d05cf42b0d0cc1281d535af416b ++
      wordBlock 18 9 0x9992449809b22499309d2829420a58d5204d4953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible11Modes.m2532.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨147,
      wordBlock 18 60 0x29635285e5204f2a982686ca6363286d195b4718126364a0792b594b591495b52d2d4c2dc52a31b18c8d932688cac632b59d2a234b4b26c8126485200f1320c55b34690254a096163102cc52b31cc0c78a32c2d1816471411c54471a128584b09722a5c8cc326b0d0ac34330d1c23470ad1cc8ab18310ad181e519c0ab2031ec91d6c519231690 ++
      wordBlock 18 3 0x999244998a40d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible11Modes.m2532.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨148,
      wordBlock 18 60 0xd02c74171d1ac74771d2c2c979226440a01d2ae90c5ad336a9102e48075281b4b1914636519d948405256d4b4bc42b71712c6c631b5cc9a3740add1a27468d25ed09b20290154803529214d69c62432b20254a0961626e70c40b314acc73232c291656461411c544a1631754c82772171c9ad4942e2ac6126354a5652d6129ed4ab2031ec91d6c ++
      wordBlock 18 8 0x3244d1a60cad931b20286752a585204d4850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible11Modes.m2532.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨149,
      wordBlock 18 57 0x91aa26e889daa449994c135354f270825e48a81d2a460aba4489812c644b59147495256f10adc446f268929ed126484a0154803c45af1320d1a40961626e70c73032c28cb8a460591856461792771c5d53209dc82d722a0c8ac32730c9dc7412bd05cf42b0d0cc346b0d1c23473225c41181e499c1281d4b5854670475b3416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible11Modes.m2532.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨150,
      wordBlock 18 60 0x2a899106e4654d1d53521414953c44ab2374caa834b0b240b8942b254009ba429400aa1b2ae90c1aa32c6d102e4606d20354a06d2b614b0b54033521014b4bc64431b18c85732b59d0c0f4488d2a209b20286d528055200d4a48c62432b203102cc5083142cc528461412858c827720b5d04cf4173d0ccf4373268789b18310ad281d2ac83416b ++
      wordBlock 18 13 0x91aa266489d92276a91266469992076489d12276509db2488c6c80a508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible11Modes.m2532.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨151,
      wordBlock 18 60 0x53143112bd2c2c942d25e489b1a27440a5ad2a878aba4310b4cb1b440b926744ad652d64500cf111bc52a31712c85732689c9d272b59cad874280d0c0344a8d1a274712d1d24a40529ed0ab23505af1320254a0c7323282ccb0b459511c50471b11d5449dc52c25531a322a5c8ad7412bd04cf4173d0ac34330268792c6031ecb116cc8c83416b ++
      wordBlock 18 11 0x9ba2334411266c6c691206499309a26274a0a40d29420ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible11Modes.m2532.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨152,
      wordBlock 18 60 0x5254d4c50ca27746b527440c5ad44079167647181267649d25295b4b591463651d25495bc446f115bc4c0314a8c8d93268dc9d274280d1a27468dd1d24a4052b480c7b5519394803c4c83156cc5a549616314211616459591c50471511c68471b12771c8267209dc8a8322b5c8cc326b1d04ab4132d04cf4173d0ac0942e298d5281dc8c83416b ++
      wordBlock 18 9 0x9912266491260274a0a50829834a78d2a6754813⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible11Modes.m2532.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨153,
      wordBlock 18 60 0x26898a78d441b94850c9c209792296b4a9182ae91201d4856527494a079403352d2f1918c8573268dc9d274280d0c0b468dd1d249406445b1180649921416bc4c83469026e70c73031cc8c78a3282ccb0b45859181646159185e4a163209dc82d72730d04af4173d0ac34333d0dcf46b0250b89710268792670c85654648c45b31690c8c83416b ++
      wordBlock 18 1 0x11266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible11Modes.m2532.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨196,
      wordBlock 18 60 0x36e70eb0b4ddc556568f2966cea2c6a8b9022ee90d91336c6ce11a396b4eb1b4c99936764e9995074559d9595b58571624459d25695b5b0b630a98cbda3cad943c652f6952065a1b9734a648d9b2b4d1b43600d31694d93938059836a640539034e58539634e60d3ae3157515604d59435654d5c138c89a32c68cb9a3ce22d018e4055600e3206 ++
      wordBlock 18 3 0xd9124c9926489⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible11Modes.m2532.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨197,
      wordBlock 18 60 0x58d1230ee8f29662e29b094b5ad2dc48b9022ee90db1b39c48e9023a469302e4c99936764e9993d64548cd5244549d15670561195c64585716c2d5b59232808ca1632f68f2b652f29686e6a1b9b2b4b806346d0db234f5b16205599226c9535610e40d39610e58d39c28e78a571515d548c89a32c68cb8a3ae698b0a62853901538068c81a5203 ++
      wordBlock 18 11 0x132644cd91626458d925ade36e71534454dcd5616560595856⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible11Modes.m2532.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨199,
      wordBlock 18 60 0x580b4d61636e71581694b18e9024d9d95670561196d6494a0252f6952065ac999216648d35018eb2255931580696b66640539034e58539c28e78c39e34eb0a3ae28eb8c3ae71565455d45575457551660d8c89a32c28cb1a3aa18eb863ae28f2863ce18f38a3cea35e5138464f585674c8f2a66aca2d018bb2235ed0e4054e0193d698c81a5c91 ++
      wordBlock 18 2 0x3b4a95a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible11Modes.m2532.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨203,
      wordBlock 18 60 0x36c6ce7923a408e91a3ac6136764f0b53d64549d158465759162445a565695b5b0b56c648d20634a98eb2652369686e5a8996b26648d9a86e6a899ab266cad2dec8b8062ec81364e4f5b162059500e5ad997240d58439034e58539630e58d39c28e78a4e50558135654d5c545755232268cb1a32e28cb9a3aa18eb8662c23540e62854e01a3206 ++
      wordBlock 18 3 0xb7122de48d792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible11Modes.m2532.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨204,
      wordBlock 18 60 0x8c0d8b5854ddc569432d8d8b79236c6d36364d9d9695b8d20654819686e5ac999216648d4d93968038d01a3c919500e640539034e58539c28e78c39e34eb0a3ae28eb8c3ae7139415595157745604d59415650d5953571515d54598363aa18eb863ae28f3863ce22d0b8d50335e50eb1a559d1674c973466aca2ec88d7b4390153d69972466ada ++
      wordBlock 18 1 0x13c54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible11Modes.m2532.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨206,
      wordBlock 18 60 0x4e5466a0b9b2966cea2c6a8b9022ee90d91336c6cdba438468e9023a46932664e9993c2d549115274561015d635a10169595a56d6c2d8d20634a98f34a52f6952065a1b9734a6a899ab266cad9b348bb20346d0e8054c8196a4c9880e6c952e898eb8c3ae7139415604d59515654d5c135754e32268cb1a32e68ea863ae13540d681d3500e3206 ++
      wordBlock 18 12 0x2e614e1ad4c9d96264982b4b80556931616c5b5acdb9c3942ceb0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible11Modes.m2532.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨210,
      wordBlock 18 60 0xb84aaecea4d9d93a665491162445b0b5b4466e215bba474911e0ad78911e48dac1dab0f6ac99ad11bb4c0ed446b5b46dcd2ba40aed124c8196a4c76932ed2255d4557715604d59435654d5c135754d660d6e609d0b178675e89d7a609e9857ae31eb9cac1bab0eead306bce2b8171681d6c2a5ba667a216b4465600d6805746d1ea4caf48ae0da ++
      wordBlock 18 7 0x15a1b5ad2ee3034ddc5db9cb531ae0ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible11Modes.m2532.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨211,
      wordBlock 18 60 0xb8c8936164e1595344560596c2576971db9c79636b2c2acb9ab528af4a2e70aba30936364e9993d64548cd5636575916b4c5b0b5b3a26e201d84676e91e1ac78a15e48579236b076ac3dab246ac99ab902b4c0ed500b846ee302b9b29364e4f5b162055a931d89076932d44c571515d5478671e9827a669eb8cac1b9d074b5112e4444e019ea4c ++
      wordBlock 18 13 0x1bca5b84ad5a1b5ad2db2856ce95b4856d6b5e3a5792b6d6d6b5c4ad0de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible11Modes.m2532.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨212,
      wordBlock 18 60 0x4ddc53c2555859d58478e11e58db531ae50b4d8d936764ed8556365a06d695b5b0b56d646d119ba6075111d840782b5e1ad78a15e485ac1dab0f6ad402bc64b41dad440b7192dd10b9402ec645881568036e245d3b479132b44eaf482d0d9b5131394155d4557715654d5d546c1b9baa1742c6b0e9ac3bab4c1b5306dc546c2a6d0f1b5112e44c ++
      wordBlock 18 8 0x6d616e52b5686d6b4b792b6e9034c816d0de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible11Modes.m2532.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨213,
      wordBlock 18 60 0x78e0ad4c6b8b0ae70aba30aeceabb4a932664d9d956365758568405b591b2666d205b8806e649d846782b5e1ad79215e48dac1dab0f6b41dad6d1b9b29580676241da4cad13ad0d9b9932ed2255951575155dd15d5459835b06e6e609baa1742c5e09d78675e9827a971eb8a7ae31eb9cac1bab4c1ad3a6bce1b71513d6159d31b846ad1193806 ++
      wordBlock 18 6 0x6d615385656059661576971db9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible11Modes.m2532.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨214,
      wordBlock 18 60 0x559596c256e615e382acb9ad132b84aae2c2b9c2aeceabb4a936364d9d93b61559c156765758d6c2d6c6b5b2666ce89b4a96e981d846782b5e1ad7aa26b0f2ac91ab440b446ee6caba409364e746c9ea48b9122ed224e50558135650559535704d5d5378275e19a7a275e982ac3aab4c1ad3a6bce26e205e885b540edd13b846958035a015d891 ++
      wordBlock 18 7 0x15a1b5ad2eb676b5b4ad6d66c6d53c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible11Modes.m2532.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨215,
      wordBlock 18 60 0xba40d32264ddc5d38476971db9cb4172e50bb9c2aeceabb4a9b0766c919b88076101dba4786b1e8807aa22b076ac3dab246ac99ad0f6b4912dc64b940ee6ca4c81968035b5b1b8916e939da4cbb48939415595157715604d5941575455d547a971eb8a7ae31eb9a7ae72b06eac3bab4c1ad3a6d1334f58556746e205ba66b540d580359931d1b4 ++
      wordBlock 18 5 0x16a0bb4b1ae52b5686d6b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible11Modes.m2532.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨216,
      wordBlock 18 60 0x6c6d537714f095b98574e11d58476e72e12abb3aaed2a4dd255d635b0b5b8856e649d44476a25e0ad78a15e48dac3cabc60af346d11bb5bc6e6caba40938056c6c9da4c77246d44c55951575455dc558135654d5c136e609baa178275e9827a971eb8a7ae6ab0eaac4aabce14f585b1aa6ee89e885b5112dd13b911158035993168057a932e0da ++
      wordBlock 18 3 0x132256ca16b6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible11Modes.m2532.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨217,
      wordBlock 18 60 0xadbdad6d6b8c893c25558596c155b095d58476a65e58d7aa62b2e6af4a2e50b4c99936364ed853c2d559c15d645a565695b5b0b56d646c999b3a26e649ba89749d1d84676a25e28579215e48dac91ad274b5102dd10b9b2ae9024f5b162055992168036e246d44c5604d595357551b9826ea85e982ad306b4e94e119b881b5111580376246e44c ++
      wordBlock 18 10 0x7617ad2c6b94ad5a1b5ad2dbda578e95e4ad7b6b6b676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible11Modes.m2532.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨218,
      wordBlock 18 60 0x76e72d4c6bb3a936364d9d9681b6c6b5b4466e981d840782b5e1ad79215e48dac1dab0f6b511ad674b9402e503b9b29364e5a00d6d6c76932e0d9b9932ed224e505565455dc557745604d59415650d5951571515d5157551660d6ea85d0b178275e19d7a971eb8a7ae31eb9aac1bab4c1ad31abce1af4a93d6159d31b0a96ee8ad0f1b540d5803 ++
      wordBlock 18 6 0x6d616e52b5686ee9036f285da5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible11Modes.m2532.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨219,
      wordBlock 18 60 0x6e615da5c76e72e12ab8b0ae70abb3aaed2a4d8d936765b0b5b2666e215ba6476119dba4782b6b0f2acc0abcd1b446ee6caba409364e55931b1b276241da4cb9932ed2255951575455dc558135650d59536e609baa178275e9827a971eb8a7ae31eb9a7ae72b0eaac4aabce1af38adc544e1193d617a216dd13b84693d695600d664c5a016e0da ++
      wordBlock 18 4 0xb4b1ab6764ddc53c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible11Modes.m2532.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨220,
      wordBlock 18 60 0x6e615d38476e72b2e6b4172e0eab84aae50bbb3aaed2a4ed8552445b0b5b0766c919d24476101dba4786b6b076ac3dab246b43dad244b49d2d440b9102e9025a931b89176932e448bb48939415604d59515704d5d536c1b9b9826ea85e09d7a275e99d7a972b06eac4aab4c1ad3a6d133b5305b8816e999d8817a216d503b744d58035a015d1b4 ++
      wordBlock 18 5 0x16a0b5686d6b4b569313226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible11Modes.m2532.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨221,
      wordBlock 18 60 0x4ddc5d38476971db9c79616b2c6b9c2aeceabb4a93c2d5b0b5b0766c919ba8976991da8976e91e1ac78a15e48579235eba2ac1dab0f6ac91ab266ad402bcd1b446ed303b5102d6d1b7442e11bb9b2932065480d564c588156d6cb5132ed2255d45577155dd15c5457551baa178671eb8aac1bab0eeaf4aae05c4f58556746e99ad444b9111664c ++
      wordBlock 18 10 0x5a82db585b4b1ae12b5686d6b4b6d216e303b43793226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible11Modes.m2532.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨222,
      wordBlock 18 60 0x75612d4c6b83aae12abb3aaed2a4d8d936765b0b5b4466d205b88575111d481786b5e44479236b076ac3dab500b43dad11bb5102e500ba40aec64bb449364e4e0153d6c6c6c9e44cb5132ed2255d4557715604d59435654d5c13571515d5359835b06e742c5e9827a676b0eead306b4e9af38ad1336c2a5e885b5112e4445a016bd22b836ae44c ++
      wordBlock 18 6 0x6ca15b3a5b437937714f095b985⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible11Modes.m2532.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨223,
      wordBlock 18 60 0x76971db9c78e09e58db531ae2c2b9c2ae8c24d9d93a665491162445ad316b5c6c6b5b3a26d205b4a96e201d846782b5e1ad78911e48579236b076ac3dab266ae40ad11bb49d2d303b5b46e11bb8912e6caba469364e5480d6a4c76241da4cacc89575155dc5660d742c5e09d78675e9827a66ab06eac3a6b4c1ad31ad1336e119ba66ad119d1b4 ++
      wordBlock 18 12 0xb84ad5a1b792b6b7125880ed0de4ddc5534455859581674e11d856⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible11Modes.m2532.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2532 : BetaIrreducible11Modes.m2532.Ranked models[3]! BetaPrefixes.p331 58 88 :=
  (((((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible11Rows13
