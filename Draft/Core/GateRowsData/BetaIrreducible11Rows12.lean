module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible11Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible11Rows12

def input0 : Chunk := ⟨50,
      wordBlock 18 60 0xb244eccd1a74881d5409614258d8585a1aa089ad69656a61429d2aa9422a858b33a416d6076502b611132445ad11bc8495b12b2a101e840ba16d68807626358a86e2a8891bca4ac99334a9440a54029918a81daa918ab192c0f1b03dac6cab344827b511eca10de8aa822aa18ab862ce19282e906ea43ba9468a54a2c5281152e4a880a36690de ++
      wordBlock 18 11 0x278d8738a260d05bd82b5c0ad902ba40b69046f18923640f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible11Modes.m2532.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨51,
      wordBlock 18 60 0xa992029858489a12a0873aa209d89ac24c13a43aa912aa44ae9856a74aea730aa162cce904bd81b5c09bc42b611256c4aca84a0216d6872b6201d880d622368ab262c2d900ae468892a264ac9932a64cada5c429910a744aa918ab192c270b19c2c6cab34482ad9135ae1690a6378299d88a8222b08aa662c258b29642b0b04cc18d60637843b2 ++
      wordBlock 18 15 0x2b4c0ad702ba411bc4474912b244b4989a229900b1bc6c840b240eccd109ed24c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible11Modes.m2532.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨52,
      wordBlock 18 60 0x86a821ae6873aa9850b0ccc13a406348199206654236408e902b6111326102e8734a2035888da2a1b8b2b64ac9932b64cd2a744a9d13a81d2a076a83daa4c9a9402a918b01d813b4055ac1ade095a448da9080ea448aa366ad230a674437386a622a988aa662aa08aa862c259282e905ca41ba90eea51a2c133b34a8454b908ce4a880a3661ade ++
      wordBlock 18 5 0x2b4cb214048d189222c903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible11Modes.m2532.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨53,
      wordBlock 18 56 0x95302b5c12b26248d096361a2686b9aa05cb31404b4b8734a4a89a83daa500b334acd1006b782ad98481a2205932429d20a912043738889622a588ac22a998b0962ca590ac24a0b933aa905ea43ba9468a54a29c50a71529c68a74a2c12bb04cec468b1422c528b31a023a5872a24233055b023b586b7a1c908ab66ad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible11Modes.m2532.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨54,
      wordBlock 18 60 0x11d26248d91b24258d84a82209db31401992113244549840ba128085b5a26f1900ce4cad9334a96d6a744ea270a9402c0f1b09c2cd1310ed610de888164c90a9120299d8889622a088a9622b08b0962ca5933aa905ea43ba946ca51ba9528a71529c68a74a2c0eab04aec132b04cec468b14a2cc68a7442ac60b03c8156c08ed61c90a8366c448 ++
      wordBlock 18 2 0x89834254c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible11Modes.m2532.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨55,
      wordBlock 18 60 0x91a42a6480961612a084b9a1a2686b9a209d8ab9a46b0a61429856aa162c708056b4199208d8c236408e9025491132445ad11b28499212d2e142e85b5a201d888ce2236898d6402b908da42809286e911ba511a98d6a6442a076a8982a270b03c6c6ca08ed025690a37a1690b1920437388a8222b090ac2906ea43bac12bb04cc42f2908cc18de ++
      wordBlock 18 12 0xad30278d89836c8500ad702b640ae92248d902b64489912b6c910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible11Modes.m2532.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨98,
      wordBlock 18 60 0xc44ab4b0b646a9999266999aa646a999aba4702a5c992a511a9cd2a744a9d13a81d2c0f1b1326c4ceb334acd13c446b215cc8d8f2364c9a372749d0c0f4689d1a37474966255ca4eab48ec44ec5a55906e66971a0b168675a89d6a676905ca51ba94eeb04cecd2ac82772171c9ac7412ad0ccf4373646b1c1aaa83c7115c706ca90dea8367116c ++
      wordBlock 18 7 0x1c489a899319126b295c0b1a595aa05c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible11Modes.m2532.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨99,
      wordBlock 18 56 0x6a979999266e919d946a999aba46b695c992a635aa076a83dac2f2c85732688d0c0f4712d2d2da3b571121c890a837aa448c4c81906e661599898669799b9c6a161a898a417290eea51a2946ca54a29c50a7152c133b14a2cc68c8a9722b5c9cc34173d0ac34333d0dcf4708a74419890ab482c448c45b31690c8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible11Modes.m2532.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨101,
      wordBlock 18 60 0xd1ad74b0a666499d946a991aba4706b5c84072a269d12ab192c0f1b09c2c4c9b1bcacd12c4c03268dca46340add0a034302d1a374749706d5c890a8c82c44eb19231320d05a5905e641b9985666161989866e71a09d68675a8586a261aaa1a417a946ea53baace1c5d53209dc82d72171c8a8342b0d0cc34332d1c2b4730c85659890686d71690 ++
      wordBlock 18 6 0xa9921c850b0cc2cce9c4a834171⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible11Modes.m2532.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨105,
      wordBlock 18 60 0x7264a9444a5b5a98d6a89c2a4c9b0bcac4c9b140ec6cab1bcacd10c4d931918c8d932959cad672b61d0c0b4712d2d2dc890a637aa448c4c81985e662619a586a161a8986a265aa986aa65aaa06aa869468a51b29528a71429c54a71a2c52bb34a322b0c8ad726b0d0ac34330d0ccb4708d1cc1aa60a7443468866241ca48ab482c448c5a432320 ++
      wordBlock 18 9 0x1c99ab13a72374ca26195ac666499a60676b1ada5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible11Modes.m2532.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨106,
      wordBlock 18 60 0xc6c82a508d02c74171d1ac7477166981a8816ae91c1ad722029d12a9402ac64b03c71910c9a372918cad87454bd1a27468dd1d274b4b706d6a448c62432b20d15ad906e661619898669619a5c66e71a19d6a261a8996a961aa986aa81cb8aa417a90eea51ba94eeab386c468b142ec528b14aecceac82c74732c85659890686d5ca48a437ac448 ++
      wordBlock 18 2 0xb244f4913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible11Modes.m2532.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨108,
      wordBlock 18 59 0x2a4c1a94232374646a994a8669999ba46a215ada5722029cd2a744a9d13a9326c4c9b334acd13c4d931910c8d932918ca5672b61d0c0f454bd2d2dc890a9122ad23c62419a5e66a619b9c682d5a19d6a161a8996a275a99d6aa86905ca41ba90eea54a2c0eab04cec468b34ab209dc82d7412ad04cf4373646b1aa6066241ca48a437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible11Modes.m2532.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨112,
      wordBlock 18 60 0xca27746b1d2c2c16d606648199506d7023a40932425ad0a56c44c9113384549116b448d21256c4b4b840ba1c2b872b6201d880d6223388bda2cad908da42f69286e4ace932b64cd2c42b7111bc846f215cc8d8f2364c9a372749d02b74303d1a27468dd1d274b4b04ed01ade8481a1c958ab7814ee0a67443738b0962ca5c9ad74173d0cce1ade ++
      wordBlock 18 25 0x2b4ccad30198209e36240d898341d92076aa468991bc719128901412e60963429851254c4982843ba12268585a1a2686b9a1cea9304f112a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible11Modes.m2532.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨113,
      wordBlock 18 57 0x254c0ad7226880963612268689a2a23c9c234b0b066484b4b840ba16d68a86e46cac6463215cc8d8f2688ca4634302d2d2c28de1236a1206888162ade93243132010dce22258b0962ca090ac24a0bc8a9722b5c9cc34332d1ac34708d1c2b4730056b042f2872a24233932a31710d1a20156c08ed61ade872431690c8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible11Modes.m2532.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨114,
      wordBlock 18 60 0x843ba1616c4a831528d142f477104e90195b076502b611132444ce1256e102e84a02142e85b5a201d908d6442b9286e4ac9c4d931910c8d93268dca4632b18d0c034689d1a374b4b04ed043b5888164c90c4c831890d15ac14ee88ac22a988ab862c258b2964a0bc8267209dc9ac742b0d0cc023a51152e1ca8888d64a88055b028d9872432320 ++
      wordBlock 18 8 0x898372508d0274254c85bda46f191bd8258d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible11Modes.m2532.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨115,
      wordBlock 18 60 0xcad70258d84a821ceac9c2015ad066481b5c1152445ad1264a102e84bda142e85b5a201d898d646f292a264ac9c42b71300c6463268dc9d2740add1a374749075b027b50ab6445698437a120685a431320d1a4014ee88a822a998aa862ce190ac32099c85c722b0c9ac72730c9dc742b0d0cc34708d1c2b473092b2b17100637a2ad9c5a432320 ++
      wordBlock 18 11 0x1ba211306260d0ad902ba40b5902da4912b6463591bc7274c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible11Modes.m2532.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨116,
      wordBlock 18 60 0x664846ca1264a12f6852a21a1b870b61cd28807622808aa224a1b92b27115bc4c0314a8c846f2688ca4632b18d0c08156b8481a1690c45af1320d1a40299d86a6222a088ac22a988aa862ae18b0962ca590ac24a0bc827720b5c8ac32330d05cf42b0d0cc34708d1c2818d60a564454b92a2317100637828d910ec8456b8ab671690c8c83416b ++
      wordBlock 18 5 0x21226870561cea9304f2708⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible11Modes.m2532.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨117,
      wordBlock 18 60 0x8689a1aa086b9a4a0ec9dd3289808d9023a4113244aca84bda14a88734a223688bda2a1e8aa222ac98b2a6402b90bda4ac99334b111bc52a31712c6463215cc8d932689c9d272918d0c0f4488d1a274712055ac1ade075b023b411eca12069080f1890cac8043738aa622ce19282f26b1d04cf4173d0ccf47320a564454b908ce4a88115ae1ade ++
      wordBlock 18 10 0x6e882b640ae931900c9223274c9324412e6843ba1226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible11Modes.m2532.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨118,
      wordBlock 18 60 0xc44af289dd142013a40634819920765045ad1256c4aca84a021cd288076423592a264ac99334b111ac446f1300c4d931712d0a034488d12a3474904ed018da0ab6443b5135ae220592b6a4c90c4c83156c0a67622b08b0962ca18b2964ceac5d53209dc8a9722b5c8cc32771d04cf4173d0ac34330d1c2b4732056b21ca8888d61c908ab672320 ++
      wordBlock 18 11 0x210ea86b8b250809532248dc94032b5cd1a444953873aa4c13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible11Modes.m2532.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨119,
      wordBlock 18 55 0x3254c09530258d8489a12e68585b1528c9c2019920952612f685b5a1a1b92b264c2dc8d932688ca4632b18d0c0a1206c4c83156cd15af469086a6222258aa622c258b28242b09282f22a5c8ac32330d0ac34330d1c23470ad1cc015ac06358454b872a242f292a224ca8c5c4018de08ed428d910ec8456b8ab671690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible11Modes.m2532.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨120,
      wordBlock 18 60 0x963610ee8585a1aa0873ab109dc54a32774d02c740b5d05c746b1d1ad416d605e50195b0ad8444c9116b4495b840ba142e852a2201d880d626358b2a6442b91bca4a1b92b2710adc5c4b1b18c9a372918cac634689d1a374712d1d2427b58437b1695c62432b20053ba1a988aa622aa08b2862ce19282f2099c9ac7473292a224acac856428d9 ++
      wordBlock 18 24 0x6e8a1ce2898372508d02741d920ad902ba40b5902da485bda46f1c64032500c9d332b64d12034900d244e1406890171b20053182585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible11Modes.m2532.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨121,
      wordBlock 18 60 0x8489a12a084b9a1cea9304f112ac9c201b5c0b694495b12b2a123684bda16d6870ae201d888da22808b2b64a8992b271300c8c032688c9d274302d1d241d6c0ab644d6b8481a1690c45af1320d1a40299d8aa862c258b29642b0933ab1754c82d722a0c8ac32730c9dc74173d0cc346b0d1c2018d610bcb17100637843b28ab671690c8c83416b ++
      wordBlock 18 4 0x89a23274ccad724c91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible11Modes.m2532.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨122,
      wordBlock 18 60 0x86b9a1ceac54a3289d04e9019920665422f608e9025490ad8444c9840ba14a8870ae1cd2888da2a888b0b62cad90bda448892b264cad9334b111bc4d931910c6463215cc8d932b61d02b74303055ac1ade08ed21206872564203c62432323cac80299d10dce2a988b0962ca59282f209dc82d74133d05cf43331152e423392a2028d986b7a2ad9 ++
      wordBlock 18 12 0xad332508076484acec640348901260a10ee8489a12e68689a1aa0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible11Modes.m2532.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨123,
      wordBlock 18 60 0x12d6e248dc9237274cd1a4412e60963610ee8489a1a2686b9a1ceac4a832774d142017940ad6445ad12d2e4a8992b27111bc52a31712c856f215cd0a034488d1c4b4b4b06b782ad911eca1206888164ada93243132010dce2a998b0962ca18b29722a5c8ac32330c9ac74133d05cf4330056b21ca8888d6423392b2a4ca886b7a1c908ab672320 ++
      wordBlock 18 4 0x5b48254c0ad704ac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible11Modes.m2532.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨124,
      wordBlock 18 60 0x9304f12a0ca277450805b5819920765025ad11324454912348495b840ba1280850ba16d6870ae1cd2880762280898d626f1912224cad9334b111ac446f1300c4d9314a8c8d932749d0a034689d1a37474904ed0256910ed610de932431320053b8299d8b0962ca0c827722a5c8ac322b5c8cc34133d05cf42b0d0cc21ca8c856423b5872432320 ++
      wordBlock 18 9 0x325080953216f689a36420506668258d1254e10ee⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible11Modes.m2532.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨125,
      wordBlock 18 60 0x6648236408e9025ad1132445ad840ba142e85b5a2280898d626f18a86e2a1e90a02468891b2a4a1b92b3b1364c6463215cc9a372749ca4634280d0c0b468dd2d2c28de8481a16908ab7b1320053b8437388a8242b09282f209dc85c722b0c8cc326b1c9cc32771d04af4173d0ac34708d1c2b4730d1cca4233c45731710d1a221adec5a432320 ++
      wordBlock 18 10 0x898342b5c0ad902ba4892b644ad0963612a08689b2708⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible11Modes.m2532.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨140,
      wordBlock 18 60 0x29834a78d2ae71106e5183947715304d4d53c44ab289dd1ac74b0b26c6caba42b694c42e316b5102e459d91b5c519d9495b52d2f10adc446b111bc4d93215cc8d932749d02b74689d1a37474929014ab23306c8c7b5445b12805519394803c5a5496163282ccb0b458591656c8267209dc82c72171d04af4133d05cf4333298d526354a0772159 ++
      wordBlock 18 15 0x32b4c4817091aa264489992274489daa324091266481d922644ad93191226898a58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible11Modes.m2532.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨141,
      wordBlock 18 60 0x274a0a40d2ae712225531432708240b8979226e90a5ad2a460aa1e2ae90ada5316b5102e4a0792d64500cd463652d2f111bc85732363c9a20a4052ac8d2648505af1320d1a40952825858c73031e28ca0b32c2d1616461591858471a12c25531a322a5c8ad72330c9ac3412bd05cf42b0d0ccb4333d1c209710460792c60d1a211d6cc45b3416b ++
      wordBlock 18 2 0x266491266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible11Modes.m2532.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨142,
      wordBlock 18 60 0x5314346b1d1dc74b0b26440c42e32c6d195b47181201d4ad852c2d4b591481b5256d4b4b530b72364c9a372749d02b744a8d1a27468dd2a234b4b250189b2029014c40331ed54a48c4c83156c254a09616314ad1616459591850461611c54471a11c6c49dc52858531a3209dc8ac32330c9ad742b0d0cc0942e26c60a6354a5652c602ac832320 ++
      wordBlock 18 5 0xc91344980a19d4a9614813⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible11Modes.m2532.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨143,
      wordBlock 18 60 0xd05c4979228074a5ad2a460aba4310b4c71032c69201d48981281e4ad652c644b591463551d254840c42b71918c6d73268dc9d272918d02b74280d0c0b4749250192648c4c834169258589b9c31c20c73031cc8c78a32c2916564605918564617b1754c827720b5c8a832330d0ac34330250b89710298d5181e499c32159d1a20c7b2475b14648 ++
      wordBlock 18 8 0x276a91266d2d249b22441b94771521432708⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible11Modes.m2532.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2532 : BetaIrreducible11Modes.m2532.Ranked models[3]! BetaPrefixes.p331 28 58 :=
  (((((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible11Rows12
