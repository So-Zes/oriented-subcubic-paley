module

public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows0

def input0 : Chunk := ⟨0,
      wordBlock 24 35 0x62c913a3248dc192660522f105289d0a45aa10995c29b5aa352aa54e473353685c53695c59bc6e624b0b72d85472d954740816740aa586d2b186d2f1976a9d989c6ea12ca5ab650aab658db8040db80c66c09656c5b2a1c5b2e6cc0226cc07132ed54459b8c2976384⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m92340.check models[7]! input0 = true := by decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 24 35 0xa3248dc192660522f10a43330a45aa10946e10995c29b5aa2ed733352aa54e473353695c59bc6e624b0b72d85472d954740816740aa586d2b186d2f1976a9d989c6ea12ca5ab650aab658db8040db80c66c09656c5b2a1c5b2e6cc0226cc07132ed54459b8c2976384⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m35478.check models[7]! input1 = true := by decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 24 30 0xa45aa10985c10995c29b5aa352aa54e473353695c59bc6e624b0b72d85472d954740816740aa586d2b186d2f1976a9d989c6ea12ca5ab650aab658db8040db80c66c09656c5b2a1c5b2e6cc0226cc07132ed54459b8c2976384⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m73386.check models[7]! input2 = true := by decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 24 30 0x10946e10995c29b5aa352aa54e473353685c53695c59bc6e624b0b72d85472d954740816740aa586d2b186d2f1976a9d989c6ea12ca5ab650aab658db8040db80c66c09656c5b2a1c5b2e6cc0226cc07132ed54459b8c2976384⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m16524.check models[7]! input3 = true := by decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 24 52 0x290ae6295ae1299ae62a97942d942e35942e36b6b136c6b04d9d284ded2a4f281d51ad6152078d52278d52378a53278d5b281d623b0a72b17176981676b81676c813848d5384cd5384ed5486cd53874aca96c2339ac2339b2a589b4a589b4aca9b5a5ca15ca1ab519cbb240dbb440bbb540bc0e654c5e0eacd9226cda225cde22529aae153478a620b0b72c173869d54a10ca5ab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m48438.check models[7]! input4 = true := by decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0x35e78d4f48134f4d2a4f4d534f58134f5d134f5d5451967051e78d535654535794535d545996705a38c2622881629898629a66629b1862c89862ca5862cb1872915c72919c729a6676288186bae686bca186bd61872ca8875d5494e384972ca89a92269a9a669a9ae69ab2269aba669abae6a11444a32468a32ca8a32d28a34468a34ca8a34d2aab40eaab41aaab4d2ab91444c0c302c19330c19670c196b0c1a330c1a670c1a6b1c5a0f1c5a171c5a6b1ccc302 ++
      wordBlock 24 14 0x10e54411154411544411554429e78d29eaca29eb0a2abae62acb182d55442ecb1835a78d35e40d35e68d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m86346.check models[7]! input5 = true := by decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 24 60 0x5998165998d65a06565a08165a08d65a36565a38165a38d662cb0b70517370519c705a5c7061aa706a5c7461aa74681d74689d76081686baca872ae1872ca5872d61875ae1875ca1875d619482269483a5948ca594e22594e3a594eca59722259723a5972ca5988226988a66988ae69abacaa32ca5a830f1a831aaa83d2aa860eaa861aaa86d2ab830f1b8342eb8346eb9040dc19656c430f1c43171c436b1c450f1c45173c456b1cc5173cc5233cc5333cc8226 ++
      wordBlock 24 15 0x2d0b0b2d5b0b35040d35078d35e7944e0d134e0d534f5d61519794519d5451e65451e79451ed54535d61599656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m86346.check models[7]! input6 = true := by decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 24 60 0x35e78d4f48134f4d2a4f4d534f58134f5d134f5d5451967051e78d535654535794535d545996705a38c2622881629898629a66629b1862c89862ca5862cb1872915c72919c729a6676288186bae686bca186bd61872ca8875d5494e384972ca89a92269a9a669a9ae69ab2269aba669abae6a11444a32468a32ca8a32d28a34468a34ca8a34d2aab40eaab41aaab4d2ab91444c0c302c19330c19670c196b0c1a330c1a670c1a6b1c5a0f1c5a171c5a6b1ccc302 ++
      wordBlock 24 8 0x29eaca2acb182d55442ecb1835a40d35a78d35e40d35e68d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m29484.check models[7]! input7 = true := by decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 24 60 0x535d615998165a06565a08165a08d65a36565a38165a38d662cb0b70517370519c705a5c7061aa706a5c7461aa74681d74689d76081686baca872ae1872ca5872d61875ae1875ca1875d619482269483a5948ca594e22594e3a594eca59722259723a5972ca5988226988a66988ae69abacaa32ca5a830f1a831aaa83d2aa860eaa861aaa86d2ab830f1b8342eb8346eb9040dc19656c430f1c43171c436b1c450f1c45173c456b1cc5173cc5233cc5333cc8226 ++
      wordBlock 24 14 0x2d0b0b2d554b2d5b0b35078d35e7944e08164e0d134e0d534f5d61519794519d5451e65451e79451ed54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m29484.check models[7]! input8 = true := by decide +kernel

def input9 : Chunk := ⟨0,
      wordBlock 24 60 0x6240d08c8131112262ac6702d0a662ec670350a66350ae635a46835aae14e068d4e078d4f478a4f489851eca5599ca8599d285a068d6298d662c1737298167298d6760b0b872b18875b0b948d13972a58972b18988d13988d539a93309a9d54a3219da3454bab440bab454bb90ca5c190eec1a3a5c5a225c5a3a5cc86562ab6b12ac6b02d0ae62d5ae1519d2851ed2a5a078d5a378a62981662c813872a58875a5c948d5394ed54a3240da3440bc19226c1a225 ++
      wordBlock 24 10 0x726b0a96ed54a2240da93ca1a9eca5bb019dc11226c4d654c6b656cd80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m67392.check models[7]! input9 = true := by decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0xbb019dc4b656cc88d6cd80ee06240d08c8131112262ab6562ac6702d0a662ec670350a66350ae635a4684e068d4e078d4f489851eca5599ca85a068d6298d662c1737298167298d6760b0b875b0b948d13972b18988d13988d539a93309a9d54a3219da3454bab440bab454bb90ca5c190eec1a3a5c5a225c5a3a5cc86562ab6b12ac6b02d0ae62d5ae1519d2851ed2a5a078d5a378a62981662c813872a58875a5c948d5394ed54a3240da3440bc19226c1a225 ++
      wordBlock 24 7 0x35e5444f58c19ab382b9119cccc0ea725b0ba96ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m10530.check models[7]! input10 = true := by decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 24 24 0x6248d08c91311126629aae12ab6f12d5b6135a4a84f491851edaa53478a5a36ca620b0b62c91372c173869d54875b5c94ed949a9270a10ca5a3248dab219dc08656c19266c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m98982.check models[7]! input11 = true := by decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 24 20 0xc5a361cc8713cc8753ccc613ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m26811.check models[7]! input12 = true := by decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 24 54 0x86b2f186b371972a1d988c16988c569a9c169ab2f19abc169abc569abcd6a32058a32118a34098ab44caab450bab458ab90c26b90c66b90ce6b91c26b91c66b91ce6c1906ec190a8c19128c1a068c1a0a8c1a128c1a2a5c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m203958.check models[7]! input13 = true := by decide +kernel

def input14 : Chunk := ⟨0,
      wordBlock 24 55 0x760a8d760b8d762b8d86b37186bcd6948c169a9c169abc169abc569abcd6a3209da32118a34058a34118ab44caab450bab458ab90c26b90c66b90ce6b91c26b91c66b91ce6c0c713c1906ec190a8c19128c1a068c1a128c1a2a5c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m85860.check models[7]! input14 = true := by decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 24 24 0x6248d08c91311126629aae12ab6f12d5b6135a4a84f491851edaa53478a5a36ca620b0b62c91372c173869d54875b5c94ed949a9270a10ca5a3248dab219dc08656c19266c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m46494.check models[7]! input15 = true := by decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 24 30 0x86d2f1ab650ac4b6d6c5b2e6c5b361cd802e06248d08c91311126629bae62ab6f12d5b6135a4a84f491851edaa53678d5a36ca624b0b62c91372d17386dd54875b5c94ed949a9270a12ca5a3248dab619dc09656c19266c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m33372.check models[7]! input16 = true := by decide +kernel

def input17 : Chunk := ⟨0,
      wordBlock 24 21 0x29aae12ab6f12d5b6135a4a84f491851edaa53478a5a36ca620b0b62c91372c173869d54875b5c94ed949a9270a10ca5a3248dab219dc08656c19266c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m42120.check models[7]! input17 = true := by decide +kernel

def input18 : Chunk := ⟨0,
      wordBlock 24 48 0x4f570b948c169a9c169abc169abc56a32058a3209da32118a34098ab44caab450bb90c26b90c66b90ce6b91c26b91c66b91ce6c1906ec190a8c19128c1a068c1a128c1a2a5c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m28998.check models[7]! input18 = true := by decide +kernel

def input19 : Chunk := ⟨0,
      wordBlock 24 58 0x729994760a8d948c16972a1d972b9d9a9c569a9cd69ab2f19abc169abc569abcd6a32118a34058a34098a34118a3450bab4118ab44caab450bab458ab90c26b90c66b90ce6b91c26b91c66b91ce6c0c713c1906ec190a8c1a068c1a0a8c1a128c1a2a5c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m80028.check models[7]! input19 = true := by decide +kernel

def input20 : Chunk := ⟨0,
      wordBlock 24 48 0x86b2f186b371972a1d9ab2f19abc16a32058a32118a34098ab4118ab44caab450bab458ab90c26b91c26b91c66b91ce6c1906ec190a8c19128c1a068c1a0a8c1a128c1a2a5c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m185004.check models[7]! input20 = true := by decide +kernel

def input21 : Chunk := ⟨0,
      wordBlock 24 52 0x622a8d86bcd6948c16972b9d9a9c169abc169abc569abcd6a11c66a32058a3209da32118a34098ab4118ab44caab450bab458ab90c26b90c66b91c26b91c66b91ce6c0c713c1906ec190a8c19128c1a068c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m66906.check models[7]! input21 = true := by decide +kernel

def input22 : Chunk := ⟨0,
      wordBlock 24 46 0x972a1d9ab2f1a11c66a32058a32118ab44caab450bb90c26b90c66b90ce6b91c26b91c66b91ce6c0c713c1906ec190a8c19128c1a068c1a0a8c1a128c1a2a5c5a0a8c5a2a5c5a2e1c5a361cc8616cc8713cc8753ccc613ccc713ccc75306248d08c9131112662ab6f12d5b6135a4a84f491851edaa5a36ca62c913875b5c94ed949a9270a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m27540.check models[7]! input22 = true := by decide +kernel

def input23 : Chunk := ⟨0,
      wordBlock 24 31 0x86d2f1ab64cac4b6d6c5b2a1c5b2e6c5b361cd802e06248d08c91311126629bae62ab6f12d5b6135a4a84f491851edaa53678d5a36ca624b0b62c91372d17386dd54875b5c94ed949a9270a12ca5a3248dab619dc09656c19266c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m14418.check models[7]! input23 = true := by decide +kernel

def input24 : Chunk := ⟨0,
      wordBlock 24 33 0x3556b14e3d2a534670534d5359e81d620b0b72c1aa745813869ae6869ca897523398e22598ea5ca1046ea10ca5ab20f1b8640dc08333c08656c5915ccc32260518d60a23a510c54b29aae13557944e3d6153478a620a66869d5498eacaa10d13c0868d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m216918.check models[7]! input24 = true := by decide +kernel

def input25 : Chunk := ⟨0,
      wordBlock 24 31 0x2eb42e3556b14e3d2a59e81d620b0b72c1aa745813869ae6869ca897523398e22598ea5ca10ca5ab20f1b8640dc08333c08656c5915ccc32260518d60a23a510c54b29aae13557944e3d6153478a620a66869d5498eacaa10d13c0868d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m41958.check models[7]! input25 = true := by decide +kernel

def input26 : Chunk := ⟨0,
      wordBlock 24 41 0x622b1876219d76289d86bae686bca186bd61875d54948226948ca594e22594eca59a92269a9a669a9ae69ab2269aba669abae6a1146ea11ca8a11d28a34d13ab4d13b900eeb9040db9042eb9046eb910eeb9142eb9146ec0c333c0c670c0c6b0c1a68dc5a68dcc8173cc8226cc8233cc8333ccc173ccc233ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m20817.check models[7]! input26 = true := by decide +kernel

def input27 : Chunk := ⟨0,
      wordBlock 24 60 0x5a08d65a36565a38165a38d662289d622a58622b18629a66729a6676019d76081676081d76089d76219d76281d76289d86bae686bca186bd61875d549482269482339483a5948ca594e22594e3a594eca5988233988a66988ae69a92269a9a669a9ae69ab2269aba669abae6a1146ea11ca8a11d28a34d13ab4d13b900eeb9040db9042eb9046eb910eeb9142eb9146ec0c333c0c670c0c6b0c1a68dc5a68dcc8173cc8226cc8233cc8333ccc173ccc233ccc333 ++
      wordBlock 24 15 0x2d5b0b35e68d35e78d4e0d534f48134f4d534f58134f5d134f5d5451e78d535654535794535d545a06565a0816⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m197964.check models[7]! input27 = true := by decide +kernel

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0x5a08d65a36565a38165a38d662289d622a58622b18629a66729a6676019d76081676081d76089d76219d76281d76289d86bae686bca186bd61875d549482269482339483a5948ca594e22594e3a594eca5988233988a66988ae69a92269a9a669a9ae69ab2269aba669abae6a1146ea11ca8a11d28a34d13ab4d13b900eeb9040db9042eb9046eb910eeb9142eb9146ec0c333c0c670c0c6b0c1a68dc5a68dcc8173cc8226cc8233cc8333ccc173ccc233ccc333 ++
      wordBlock 24 17 0x29eaca2abae62d0b0b2d5b0b35078d35e78d4e0d134f48134f4d534f58134f5d5451e78d535654535794535d545a06565a0816⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m79866.check models[7]! input28 = true := by decide +kernel

def input29 : Chunk := ⟨0,
      wordBlock 24 31 0x3556b14e38164e3d2a59e81d620b0b72c1aa745813869ae6869ca897523398e22598ea5ca10ca5ab20f1b8640dc08333c08656c5915ccc32260518d60a23a510c54b29aae13557944e3d6153478a620a66869d5498eacaa10d13c0868d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m40500.check models[7]! input29 = true := by decide +kernel

def groups : List ChunkGroup := [⟨cubeModes.m92340,[input0]⟩,⟨cubeModes.m35478,[input1]⟩,⟨cubeModes.m73386,[input2]⟩,⟨cubeModes.m16524,[input3]⟩,⟨cubeModes.m48438,[input4]⟩,⟨cubeModes.m86346,[input5]⟩,⟨cubeModes.m86346,[input6]⟩,⟨cubeModes.m29484,[input7]⟩,⟨cubeModes.m29484,[input8]⟩,⟨cubeModes.m67392,[input9]⟩,⟨cubeModes.m10530,[input10]⟩,⟨cubeModes.m98982,[input11]⟩,⟨cubeModes.m26811,[input12]⟩,⟨cubeModes.m203958,[input13]⟩,⟨cubeModes.m85860,[input14]⟩,⟨cubeModes.m46494,[input15]⟩,⟨cubeModes.m33372,[input16]⟩,⟨cubeModes.m42120,[input17]⟩,⟨cubeModes.m28998,[input18]⟩,⟨cubeModes.m80028,[input19]⟩,⟨cubeModes.m185004,[input20]⟩,⟨cubeModes.m66906,[input21]⟩,⟨cubeModes.m27540,[input22]⟩,⟨cubeModes.m14418,[input23]⟩,⟨cubeModes.m216918,[input24]⟩,⟨cubeModes.m41958,[input25]⟩,⟨cubeModes.m20817,[input26]⟩,⟨cubeModes.m197964,[input27]⟩,⟨cubeModes.m79866,[input28]⟩,⟨cubeModes.m40500,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span92340 : cubeModes.m92340.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span35478 : cubeModes.m35478.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span73386 : cubeModes.m73386.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span16524 : cubeModes.m16524.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span48438 : cubeModes.m48438.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span86346 : cubeModes.m86346.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span29484 : cubeModes.m29484.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span67392 : cubeModes.m67392.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span10530 : cubeModes.m10530.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span98982 : cubeModes.m98982.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span26811 : cubeModes.m26811.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span203958 : cubeModes.m203958.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span85860 : cubeModes.m85860.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span46494 : cubeModes.m46494.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span33372 : cubeModes.m33372.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span42120 : cubeModes.m42120.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span28998 : cubeModes.m28998.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span80028 : cubeModes.m80028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span185004 : cubeModes.m185004.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span66906 : cubeModes.m66906.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span27540 : cubeModes.m27540.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span14418 : cubeModes.m14418.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span216918 : cubeModes.m216918.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span41958 : cubeModes.m41958.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span20817 : cubeModes.m20817.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span197964 : cubeModes.m197964.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span79866 : cubeModes.m79866.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span40500 : cubeModes.m40500.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows0
