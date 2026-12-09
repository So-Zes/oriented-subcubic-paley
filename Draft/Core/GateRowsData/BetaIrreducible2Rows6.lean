module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows6

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0xb688437412d3214a986a66233089bca4330934ab1751c6d672732ca46b478ad2d3015ad0634819100664822f60a56c427010bd844881132445498686e1b5c872b61d94876b222368898222f68a86e2da5908da4ac992d2e4cadc5b5b1712c846f215bc89834689d1d24142d0606c22360a06c4236110b61b1b8ac6e4274c5e4b23a4d06b74274 ++
      wordBlock 18 60 0xc62601d12846b62b9c906b7181bca06f406e0b0942ce2904cc233010cc0452886e7222e6902b7106ec585b191bc656f295bca66a4b8c931b01b5c076502da5136aa203588ac22ae18b09722a0c9ac74133d1c282264089d02276112b61dad8899a2274889da2a648ae922c64c899b2274c89db22f6c98db2676d0bdb4636d19d816d106d6426f2 ++
      wordBlock 18 5 0x2406e134ab1953131b01d54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3816.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0xc8677478ad2d30942d252a095ad25b5897122686c9b1b26d70a63629bc4aa1b2ac6cab592ae90c42d318d8c6ca31bc916d64606d19104656d1d94476b1263649bc5281b4a56d2c644b591463651b294c2d536ab102ec446f115bc5b5b1712c80d7215bc9bc740add1d24a676319d916d1472b526f24a4694689c46b716d1c5e4b23a4c9bcb41ad ++
      wordBlock 18 58 0xd16349cad332b523a4d01b89c6c50ac09dad29ac4aaa1481d9236451e2b106ec42774771331b09a994a6691616461611d544898127714b0972771d1223470a2ad8cc4ad31bd8c74932a24cac9466491cd24744946f151bdb2276c98db2676d08db42f6d19db46f626970a7322a468c46832e30cdac4626126b14a2614274c5d471b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3816.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x58919660e8f4aa548597054b42d2d400b5ad2ed84bba435204d50035b44d6f135c48d79239214ea1b3ad3138404e4093c644f5913da24f6a956d15640d67495a06d68405a56e32468ed863c2d8f2b63da2948da528094bda5cd298a026a899ab266b4c9ad70b4402e990bb6339100e6ce4e2013cad562015d9559a2566ce8cc0253009744a5d95 ++
      wordBlock 18 60 0x5ae7257713a16152b08d4a1322636348e4c14ce9159828cd126549371513aa199c28b5282eb84d6b135dc4ea0b4e6093cea4f4a956165a161699a8f0965374958da5c549755264889a9726b9c3817950b58c4acd91339034e70a3a468eb8c4c999527455dc558135654e32268cb9a34a9992355992949c26b592e40cba2335614ea5c4e50d56b1 ++
      wordBlock 18 1 0xbcea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3816.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x4e10139024f0b53c644f6895636559d956d159b2967495a06d68405a56db02e6c2b5b1ad6e101b9026e991bba4740cdd07676101d8807644dd99278075e8407a409eb4cac0bab440ad2a6b500af68ad076b43dad440b5402dd12b7652e11bb9102e485b9326e5004e40d3cad5620166896c0adb9036ed8dd8d27ab26d035b5216e01eb856ee549 ++
      wordBlock 18 60 0x4e88d3aa1b5dc53cea4f4a9670a5a161b5ad74a01d81376609e28079221e858ae102e84078b19ba23b561557715654d5c545ad71b4a978275e9827a669ea5c7ae32b06ead306bd2ab44ced6d1b5bc53dac566495cd25744969187ad6eb4a8ad6b539434ed8d56b157055624659839b0ee6e309bae1742d5d485ac4aeb541b5506dd54b817ae6ce ++
      wordBlock 18 11 0x16b9c79036e78a5a971e3847963559825ac6db42d7a82ebc25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3816.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x97056601e98b1a66ceac4aeb903b45ced541b7552e05e0c91833a40d2a435ad149d052f61520458d21891064851932469021a46a32808ed863cad948da524494a0252f69734a5d94989126a89ac0bab440ad2a6b500af68ad0f6b5206d500b734add12b7652e01db9216e5000d0b462468cc0253009744a63009ac6ebd64b7656e01eb856ee549 ++
      wordBlock 18 60 0xe99052b01a16231ad8cd12b880b6202e88094ac2538498e126b8c9ae72b528b9036e8400e88c660e8c4aed0b50d3a438c20ed8455411654c638419634699a1ad7232e68eb86503395bc6601dac3bab902af38ad903ba40832600e10058401620064881a10068808ee923c64ad6b6bcadb922032260e50c3b6315614581319036302b8e88e3d2a ++
      wordBlock 18 3 0x6a0bba3083528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3816.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x7a201e91a7aa25eb4c7ad72b02ead102b4a9ad402bda2af6aad033b41dad440b5402dd12b7652e01db9102e48db9327302ecca033300ccd935033d49d35280d4c0356d1d5bc7601dd846f6300d9a2766cad9d25b02b6e40dbb63740d5d0f676349e01e7ab26b02baf592d035b5216dd95b807ae15bb9527302bcc6b733a4d5e4b601ed891b66ce ++
      wordBlock 18 45 0x1dd54b9e2b3ae16f3aad771dae71d982b930733446e50ed585d8b19e95bad2a2b5adcc9835270d4bd9b8c2742d5d48578919e8c2ad506b903b5506e05eb891b312bd42d75384d521763846c0b9b0ad6e101b8806e991bb61740cdd8807644dd99278075e840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3816.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x1903466ce8c0ae3a238f4aa503597056601e98b1a66cece40f50b5d5217619dd8e13678a0cd9035ad1520458d21664862441932465491a56e32668ca023cad8f68a5244949d2528094bda62449a86e6a899ad733266cca035280d5c4b601dd856f6244d8a036689d9d24342d0e40c52361891a33008ed8e53009744a63009ac6f31adcce936246 ++
      wordBlock 18 56 0xd604c3c250d4a05d128c6b75616da06f699a1734a30ad94e126b8c9ae733226ccd1352b0d5403695b17056312bd983832e60d3a43da214dd0554115bc463448cb9a3ae1940ce56f1d5d4759030c98032640d2a035000e10052701540064881940068408ee923c648f6b25270cc9835270d59d832260ed8c55851604c5d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3816.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x340d4dd953a971503555ac5601e58919660ecc4af3903ced8f50b5d52176384d9e28b42d2d6b4bb612ee90d48135b44d6f135c48ea1b3ac6d39024f5913da255b45584059b29681b5a56f302ecc2b73280ccc033364d40cf5244d5b475712d856f6280d8c0367492d100ba6435100d67639b39588057655668959b396880cc0af31adcce9366ce ++
      wordBlock 18 55 0xbcea4cb9b34c154ac0bd2acd504bcad3930533a45660b3440d5103644037054dc542ea84bc2d35ac533644e30956165a161699acd4035500d940150b5d5617605e2f6a8e70a3ae713266549d15813571516b5ccd2075751d5dc7648535bc8e4883aa24eb594f6b158d25644159925744b52f6d59db56f62e40cba23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3816.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x912a644ad91b3a46f124c0093a428cc0a73230cc0cb8c451a11751491012549511a14c6c862621a998a2622ce29220248d2256b497122686c9d94280d4a6362a86cab1b2b694c02b300ccc42d440b9281b4ad652c64519d94b4b530b616d6870b61cad8734a201d908da4a8928e90a91a308d8cdac450b51b59509d14549852a616d189bca281b ++
      wordBlock 18 59 0x9a234983a4c1529c28a78a531514d5486a861ae13244112604654e22e689220a226336511b6151036181389b289ba431c28c73231e48cb0b471511c6c475922a998aa862ac98b2964cd2240ac99132646c9d95276a8a01e300b8c03544075102b480792033481d92266489d122764ad8d403584076102b8807a402e900d640ad903da448d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m4788.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x659599a9969a25a6b171e29c79272e3294e9a69729a64aab26ace2b2c2ecc6c44079181b4656d1c2d480752035489c12636499d9281b4a56d2b594b191402b509c14b4b530b591ad652a1999267651a076702b5ca89736aa96d6a6442a11bab192c0f6b1326c6cab1bc9142d515254b4c699d9ada2709d1c676a5b469b1baa46aaa64b09d2cac9 ++
      wordBlock 18 60 0x69215a488702d5c2b0a44ae9260a499a9300a84cea858b240ec910b244ac91369e2a9ae146d85440d73652a902461411c54471b11d6449d252c25661419a6468275a19d6a262905ea41ba90eea51a29c54a7192c133b1422ccd2b33aacd12440ad201e489d14035508d99d9568999a27468e91c48d712a6a266a89d1146845d452549511a14c6c ++
      wordBlock 18 12 0x73152a70a5250d4953a9421c58da8b994d5444981926064e91a05e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m4788.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span3816 : BetaIrreducible2Modes.m3816.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span4788 : BetaIrreducible2Modes.m4788.Ranked models[3]! BetaPrefixes.p33 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))


end Seven.GateBits.BetaIrreducible2Rows6
