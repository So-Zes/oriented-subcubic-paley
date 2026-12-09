module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible4Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible4Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x86610dc223444e88b11182a3b9478a96172e2e6354d2aa16745ce95a52c4a7095506ac0d611ad635cc6c09d853b3077052eaa605dc33b8b131c2640dc98b9437305678ad0b5a30b4a16a0cd4b9aa708cf18103a5885d51102a59670cd1a5e5140eb88111aca99a5651b187951744d6b0c ++
      wordBlock 15 60 0xa70d5acac085a51b5876cd320468c3d4b3b26b6866d45213c43b8897146829d05958bab189832a06660d2e1a9c382873b0eaa205d426a8675170233046e09ac5398a8985330a885570ab99594ab395877312e644cca999a335296a82d605c6139427442eb85e113c6a7a5501ae059c173 ++
      wordBlock 15 60 0x2c2c6e70e2a1c6c413a82d53b8a8585532aa85612b06e65ccd3a5d50bcea825704ce15845288e151cca505cceaa2674dd2bb8d953b8a982772c6e70ad305a66b5c66b9c21d64840996139e313475550cf2334484091652baaae36440d515b34b6a26f0cf4b20bac4698f1d202245948eb ++
      wordBlock 15 26 0x15124609981492612584268921724a249818e844488cd91cc245d881311b62b8466a901522ceb5b6a5bda1a41788371528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible4Modes.m434.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x2dac5bb8daa1b5c49609b85378a9185b3ab69613844a8896124a25a5cb739b1536a884f14e82a505d58c28185832a06660d4e1cec426a8a8115822e046e09cc542c29985732b396035c2b086e113a228445288b111dca5c5cc6a21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 12 0x38a4aa92384965234b69ad9598aca48cd52c266969258⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible4Modes.m436.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 15 60 0x322064a0eca1dac49329285258a6e14de2a4615acab6156e2b6756d2c00b805700ce484490a925124aa4984932225c53a0a9416162eac6660d4e1b9c382884d517027314ee2a661510aa995542ae65672c0b389d1142229445888c151c2a399477294172e2d0cea3304d62ab861984d2a ++
      wordBlock 15 20 0x2e5c8ad15524c2a99da457890b139831a083d51122ca482ed202e459c8e89a14405880f102e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible4Modes.m436.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨3,
      wordBlock 15 60 0x9a5a495892f1d9c3b588981138249d494a92d6019c26884e1242e495c93396972dce6c54daa20bc41b884f112e30a06160ca8199835386e70e0a205d413a82d509aa37050b0a661510aa995542ae66035c0b3825704ce1b845888ee5282e5c5cc6a28d05959358aca582e711a23c54b0b ++
      wordBlock 15 6 0x15521813474095c219b4b33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible4Modes.m436.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨7,
      wordBlock 15 60 0x91d52c266851016203c40b892a125c24d87650ece1dac403a809501aa499494292c55acab6156e3002e015c0338d951baa379490a925524c889716162eac6a70dce1c1438a871b0e76205d4e629dc5510aa995542ae65612ace58167182a38547328ee5282e5c5cc6a99d46971358cd2a ++
      wordBlock 15 29 0x22b4554914a6384cab322bc4cb89ce146d2ca4604d07aa224484a91752b8a89b55c8b2920bb41ab866d1026206c66a8ce51e26405c8b3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible4Modes.m436.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨8,
      wordBlock 15 60 0x91672ccc92b201d406a8961130249d494a92d613442708de5242e495c93396972dce6c54daa20bc41b884f112e30a06160ca8199838287150e361cec40ba827505aa13546e0a1614cc2c2559cb01ae059c12b82670dc22c4460a8ee52e2e6354cea28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 3 0x9a991d02570⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible4Modes.m436.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨10,
      wordBlock 15 60 0x32306d50dae201d404a80d525826e14de2a4616ceada5895112c236546ea8de524224944930213c53a0a94175632a06660d4e1c1438a871b0e76205d426a8a8115822e046e09cc54cc2b99584ab396158437089d1142229445888c1531aa67510ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 13 0x1c5285e12622605115e8ae119aa40548e89a5a49509361910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible4Modes.m436.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨14,
      wordBlock 15 56 0x7a5b5adb52db6e66ddcf68ab68d6f1b6896d4edaa5b73b6e9ad335ae6d85db1bb66b6ceb2a6658ccb999a334c169d2d4a5ac0bc6aa5694b129a25374a9835606b98d853b287654ecc1e2c4c6899317286e585cb1ba16b4a16982d335aa718773ae1a2e775530cee78a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible4Modes.m436.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨15,
      wordBlock 15 60 0x6dd2e4a9da0bb61a02740cea40d4b1ada35bc6db8dd84bb29a42b48d6d85db1bb6736ceb12e668cd305a74b5296b02e509d10baa1784542ce95a54c1ab035846b98d751aee3660ee0a64c5ca1b96172c6e60ace15a50b5066a9cd719ae71913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 8 0xaeecc3b68bb5336605cd285a54b6e1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible4Modes.m436.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨17,
      wordBlock 15 60 0xd617b509933326e6942d2a5ed15013a0675206c81d933b6876d4edb9dd84bb299217246e49ddb05b6136c56d8cdb35b671837312e654cd605d10baa178d542ce899d2b4ab035846c29d943b2a7660ee0a605dc13b943742d6942d305a66b5066a9cd719ae728b9d384ad63604f1c2678a ++
      wordBlock 15 3 0xf2968a9e409⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible4Modes.m436.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨21,
      wordBlock 15 60 0xa0674952a58db51b6e37653006e01dc4898973365690adb09b6336ce312e668cd4a5ac0b9427442ea85e113c6a79c4f3aa859d2b4a5895606b08d731aea35dc6cc1dc14b8a9817716264c5cc159c2b42d6942d419aa735c66b9c644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 9 0x5336c739a26da50b6e26dd4e409c955013⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible4Modes.m436.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨22,
      wordBlock 15 60 0xd599b27593736e26dd4f68a9225254a4e9640ec89d933b6876d4edb9e00dc03b891312e6485c91b927736166cadb05b62b6cd306e625cca99e113c6a79c4f3aa859d133a589614eca1d953b3077052e2a605dc13b8b13262e50dcc15a16b4a16982d335a831c615173c81b9e2b4616a5c ++
      wordBlock 15 5 0x5234b025866f3c16ac4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible4Modes.m436.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨24,
      wordBlock 15 60 0x6ddd491292a5274ada35bc6da25b54b6e9803700ee244c4b99b0b3656b44d699ad736c2ed8ddb3aca9997333466982d3a5a94b5817844f1a9e713ceaa5694b129a25374a9835606b98dc14b8a981771626344c98b94372c2e58dcc15a16b5066a9c61dce309d70dd54c33b90374616a5c ++
      wordBlock 15 8 0x6f02f4b6b5b5791b4a98637222ed0d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible4Modes.m436.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 15 60 0xa16748d295a52c4ab035846b98d791b0a7620ecc1dc14c0bb8b13222e4c5ca1b982b40d685ad285a83354e6acc22dc55a0b4b18d835b8725106ea3b04f62a361590ad2562dccc99a00b8027642f5aa0d9c3b08ad1192a525cd6aa3674812a00d7b1b127725306ee204c89b992b4016adc ++
      wordBlock 15 60 0xd2b5a8735461893464cd5a1e92c44da7615a5b46c6a4b213c44b88af14e82eac6340ca8199835387050e561cec40ba83d509aa2e046e08e81398a9985442ac655ccace5625cca9998333466852d4a5ac0b9427442f089e353d6280d702ce0d5c37089d115222c4460a8ce51dca5c5cc6a ++
      wordBlock 15 60 0xa2ed4852aa056b6b1816b130cde380ca81a02b44de8c0d4b7b508857111e2b505c58cac1990343870b103aa11d45e08d81318a9585432b19585733666a02d6a5dd0bc2a78c501ce055c2f0899116a2319474a951730aa839d284a5e958c6b88d843b327735308ee284c99b94173a56842 ++
      wordBlock 15 52 0x30a67148e36a2a65448aa6d552450d8c131c2639b4c0a252c4b60cb422d84a4a96c22d8484b92d12ecc876919b24285948c4d9a5b42ec866d11223364842917535b2ca461dace01a10b8c07a5b03b60bb4336881311b62b846b6901522ce584cd2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible4Modes.m438.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 15 60 0x88d719aa35b47899a5a4960b771b54493092c1370a9305b3b09a2494493096e7362884f14e82a505d58c28185832a06660d4e1cec426a8a8115822e046e09cc542c29985732b396035c2b086e113a228445288b111dca5c5cc6a21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 31 0x8dd129aa59d4e6aa67555242b686e70dda276c52d8b131636435c97292e7262a4c5cc6b313c696ce969d5243368cd535b2a5b55c8acc6076c176⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible4Modes.m442.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 15 60 0x8813102e3c4c80a901722ce4744b0a202c64a0ece2499494292c5370a9305b3b002e484490a925124aa4984932225c53a0a9416162eac6660d4e1b9c382884d517027314ee2a661510aa995542ae65672c0b389d1142229445888c151c2a399477294172e2d0cea3304d62ab861984d2a ++
      wordBlock 15 18 0x15122aa498144858c091813302c626cc741d2d3aa48395112242155c0b292076c336⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible4Modes.m442.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨3,
      wordBlock 15 55 0xb28492b125e24dc767124ea4a5496292d6134490b925724ce5b9cd8a20bc41b884f112e30a06160ca8199835386e70e0a205d413a82d509aa37050b0a661510aa995542ae66035c0b3825704ce1b845888ee5282e5c5cc6a28d05959358aca582e711a23c54b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible4Modes.m442.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨7,
      wordBlock 15 60 0x5942b292076c17683170cda204c40b881b11b63c4c80a901722ce4754b099615342880b125424b849b1012a499494292c6005c90a925524c889716162eac6a70dce1c1438a871b0e76205d4e629dc5510aa995542ae65612ace58167182a38547328ee5282e5c5cc6a99d46971358cd2a ++
      wordBlock 15 33 0x1a9b38aaa1755122c5d8567182639b4ab3981531b4876915624284858997165230266058c4d9a5441ca866d1122225444c8cd9210a42548ba95c5350aae4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible4Modes.m442.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨8,
      wordBlock 15 59 0x69511cc245d55c8b2763c4125624bc49b912c249d494a92d6134490b925724ce5b9cd8a20bc41b884f112e30a06160ca8199838287150e361cec40ba827505aa13546e0a1614cc2c2559cb01ae059c12b82670dc22c4460a8ee52e2e6354cea28d05958d2e2ca582e711a23c54b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible4Modes.m442.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨10,
      wordBlock 15 60 0x91d123aa5844d2d24a8497093614982ddc6d5124c24a049609b854982d9d8dd524224944930213c53a0a94175632a06660d4e1c1438a871b0e76205d426a8a8115822e046e09cc54cc2b99584ab396158437089d1142229445888c1531aa67510ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 22 0x2286c5898b1b30288ab12142ca860490cca42548ba9ad9598c176881b11b633546b68f111e2640548b0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible4Modes.m442.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨14,
      wordBlock 15 57 0x36c66dccdba5b773d82b6876d12da9db54b6e76dd35a26d82db0bb62b6c6ed9adb3aca9996332e6668cd305a74b5296b02e509cc13c6aa5694b129a25374a9835606b98d853b287654ecc1e2c4c6899317286e585cb1ba16b4a16982d335aa718773ae1a2e775530cee78a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible4Modes.m442.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨15,
      wordBlock 15 60 0xd18bb43581336e16dd2e4a9da0d013a9636d06da8db71bb09a42b6c2ed8cdb1bb6736ceb12e668cd305a74b5296b02e509d10baa1784542ce95a54c1ab035846b98d751aee3660ee0a64c5ca1b96172c6e60ace15a50b5066a9cd719ae71913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 7 0x15cdadc238c0a2ed4cdac59e8c0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible4Modes.m442.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨17,
      wordBlock 15 60 0xb6679e2744dea5ad4b7b277686ed4264dcd285ec15013a9636d0eda9db73bb0992776c16d84db15b6336cd6d9c60dcc4b995335817284e609d10baa178d542ce899d2b4ab035846c29d943b2a7660ee0a605dc13b943742d6942d305a66b5066a9cd719ae728b9d384ad63604f1c2678a ++
      wordBlock 15 2 0x2b2b56b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible4Modes.m442.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨21,
      wordBlock 15 60 0x6dd4e4a9da0d013a9636d06da8db71bb09803712e66c2db09b6336ce312e668cd4a5ac0b9427442ea85e113c6a79c4f3aa859d2b4a5895606b08d731aea35dc6cc1dc14b8a9817716264c5cc159c2b42d6942d419aa735c66b9c644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 11 0xccba8bb58b3b4a9866f22ee89bda15b50981336e2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible4Modes.m442.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨22,
      wordBlock 15 60 0xc3378e032066540cf05a26f52deac4d617b4376a1326e6d84db89b755254b6876d4edb9e00dc4b99b0b6c16d8adb34c1b989732a67284e609e113c6a79c4f3aa859d133a589614eca1d953b3077052e2a605dc13b8b13262e50dcc15a16b4a16982d335a831c615173c81b9e2b4616a5c ++
      wordBlock 15 12 0x68dcd501b3736a6794af4b690a56b6b4a76952d99e19a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible4Modes.m442.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨24,
      wordBlock 15 60 0xd015a26352d6b09d939b435b6336e66dd4dbbab60db44b6a96dd3006e25ccd85b6176c6ed9d654ccb1997333466982d3a5a94b5817844f1a9e713ceaa5694b129a25374a9835606b98dc14b8a981771626344c98b94372c2e58dcc15a16b5066a9c61dce309d70dd54c33b90374616a5c ++
      wordBlock 15 7 0x14dd9bc0d781b0256b06d98dd44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible4Modes.m442.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 15 60 0x48ba956135b2a5b55c8b2916b040ed81eb05ca0bb43a88d6d1e223c4c8b391e12b22584cd2d36bc7640ed426f556b0ad8236446f09b5136ac89714e82b505d58ca8195833206660e76205d45c08bc11b0237052b0a6615ccace581670bc21b844c889d116222d447729716457907ac1ab ++
      wordBlock 15 34 0x11bb277050baaa9162ec2b3856d0dca266c4ed8a1b14b62c5c5a98b571c264b9498b93572ace67410ec233646ac99716522f20696ce969d5242bc85d90cca19b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible4Modes.m444.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 15 60 0x84650cda204c68e8f13202a419488b959134b66a5101c322c76a100ca0315b40b686019448b8d912d225a54da89b56427889714e82b505c58bab195033306870d4e1c1439d884d51b826314e62a66150caa215732ae861b844c889d116222d4460a8c651d2a3b94a8b97168e820d5c548 ++
      wordBlock 15 25 0x1a9e826d14b64b911ab262c4cb8c4d98e83a2a74b4ea92176444888d119aa3364842a06544dab31594903b60b94176⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible4Modes.m444.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨3,
      wordBlock 15 60 0x8f11202a445c8b394e732ae696901c295852b8c8f1b5e3b20806513aa919523aad616d02da184e509ce245c4ab213c42b888f112e2eac6540cac199033306870d4e205d40ea847509aa73152b0a66150caa215732ae86035c073815702ce2c4460a95172e2e635115e39588e8158cc672 ++
      wordBlock 15 15 0xaa915d04c0a2ab05ab8e969d52484299d56522d1d866d1026236c6b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible4Modes.m444.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨7,
      wordBlock 15 60 0x8d1d1e223c4c80a905520ca445c8e89a9440b0b6a1916403280c5132ada1805500ca245cb4896944278a7417162eac6540ccc1a1c35387050e161cd439d884d517023704c629cc54cc2a195442ae655d0ac6559cb01ae1b844e88b11182a319474a8ee52a2e5c5cc2a98d463411d04548 ++
      wordBlock 15 18 0x876989b41ca86650cda22444688cd9232a5705032ab920b9417683171026214c46d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible4Modes.m444.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span434 : GammaIrreducible4Modes.m434.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span436 : GammaIrreducible4Modes.m436.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12)))))

theorem span438 : GammaIrreducible4Modes.m438.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input13 (by decide +kernel) h13)

theorem span442 : GammaIrreducible4Modes.m442.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input16 (by decide +kernel) h16))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input19 (by decide +kernel) h19)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input22 (by decide +kernel) h22))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input25 (by decide +kernel) h25)))))

theorem span444 : GammaIrreducible4Modes.m444.Ranked models[2]! GammaPrefixes.p31 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input29 (by decide +kernel) h29)))


end Seven.GateBits.GammaIrreducible4Rows0
