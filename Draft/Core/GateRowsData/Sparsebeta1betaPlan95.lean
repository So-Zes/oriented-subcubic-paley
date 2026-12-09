module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan95

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1544 : Array Nat := (wordBlock 8 60 0xb0000000b000000a1000000a10000a1a10000a1a100000000000000000000000b0000000b000000a1000000a10000a1a10000a1a1 ++
      wordBlock 8 4 0x0).toArray
def d1544 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.low 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x555656545450505555565654545050 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b1544_0 : List Nat := wordBlock 24 60 0x2b8a75285b6b281580281055280d7627dd6426053825d836256b5424f6f424e36724d56e24cfb024ccd11f92aa1efc7e1ea9f11da7291da16b1d9e8c1d819e1d7be01d79011c6ec119b3cb187d5518646517a8ae17309616a4c0169a6a1694ac16695c165359164d9b164abc12f627104d671002510f4a9f0f44e10f42020ed9fe0ed4400ed1610bc7e20ba2570a07db07f6cf07f11107ee3207abb907a5fb07a31c04750704741202449002436a01a65a01a5c7 ++
      wordBlock 24 15 0x832efb7773276e8a3730a8712ff2b72faf3b2f3e9a2d59082d36be2d337d2d29582c25392ba6672b93122b8d54
theorem h1544_0 : d1544.checked b1544_0=true := by decide +kernel

def bad1544 : List Nat := b1544_0
theorem ok1544 : d1544.checked bad1544=true :=
  h1544_0

def codes1546 : Array Nat := (wordBlock 8 60 0x870000008700000087000000870000000000000087000000000000008700000087000000870000008700000087000000000000008700000000 ++
      wordBlock 8 4 0x87).toArray
def d1546 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x111101011111010 ++
      wordBlock 1 4 0x1).toArray.map (fun i => commands[i]!)⟩

def b1546_0 : List Nat := wordBlock 22 21 0x2fbd81bef3bafbc5bbeef2299d80a6753e99c8ba6716a17bca66d3019b45e66cf2d9b2d64b2f84d071f1bcffc6a6c7161f8c3913a0bca501c961
theorem h1546_0 : d1546.checked b1546_0=true := by decide +kernel

def bad1546 : List Nat := b1546_0
theorem ok1546 : d1546.checked bad1546=true :=
  h1546_0

def codes1550 : Array Nat := (wordBlock 8 60 0xb0000006500000065000000a1000000a10000a1a10000a1a10000000b0000000b0000006500000065000000a1000000a10000a1a10000a1a1 ++
      wordBlock 8 4 0xb).toArray
def d1550 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.high 2) (.low 2), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x575656545450505757565654545050 ++
      wordBlock 2 4 0x57).toArray.map (fun i => commands[i]!)⟩

def b1550_0 : List Nat := wordBlock 24 24 0x91b32b8c9abb7b277e2fb58c2fa5782fa4832f06ee2ebbe62c3a472b0d0e2a9c82260b2725e38125d61b25d5881d79321bb16d1b8be919be5218683918602f185f090f4a0c07a65d
theorem h1550_0 : d1550.checked b1550_0=true := by decide +kernel

def bad1550 : List Nat := b1550_0
theorem ok1550 : d1550.checked bad1550=true :=
  h1550_0

def codes1552 : Array Nat := (wordBlock 8 60 0xa10b0000000b0000a10ba100a12da1c300000000a12da1c3000b00000ba100a10b000000a1a100002da100000ba100a100a1000000a1000000a1 ++
      wordBlock 8 60 0xb0000a10ba100a12da1c300000000a12da1c3000b00000ba100a10b000000a1a100002da100000ba100a100a1000000a1000000a100c3a12d ++
      wordBlock 8 8 0xc3a12d0000a10b).toArray
def d1552 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.low 5) .zero, .directed (.high 6) (.low 1), .directed (.low 1) (.high 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 3 60 0x24224a24204310924310a250211240258250208248248 ++
      wordBlock 3 60 0x24a24204310924310a250211240258250208248248303 ++
      wordBlock 3 8 0x303242).toArray.map (fun i => commands[i]!)⟩

def b1552_0 : List Nat := wordBlock 22 60 0x6db10db3e306cb871a8e496a317d99c44663b7997f3365d1d19737f64ae399162c5d31dd7010d5b6d616536b594915589f355c701564c35527dd51688544f31513394ca7d92de8c4ae35d1222f435b150b11033fe80cb436323a04af7cb2ab184a86ac231ce0858f81b557c689f51991004fb0310d77430adc08b970105c30412740fda403c0f80e0930377780dce903171c0ba2802496008cee02316c082440199d4046a8 ++
      wordBlock 22 40 0xe4151b8dfc2e1bf27849b2e0d22382523e090bb5dc09d4829b44c61d016233ba1ece51a726849c733771cc4ac4acd6fc483b402c6cde60ae94d6b2c44ac70c299a1f9ec372765729cfef657d8d95dece3c06c80f165fc5837d5795d456c709e99c26b16ea5f1ba4356e8c3db89b6
theorem h1552_0 : d1552.checked b1552_0=true := by decide +kernel

def b1552_1 : List Nat := wordBlock 24 60 0x6a9d5769d74a6967e46937386936a56884cd67f5b6674d626701f866dc436674bd6672d364ab476472df6472db5eea685ee9d55d328e5d179f5d00925cff9d5cb5285c8f73572fd055469355165755153153fe815344d75342ed531e8f52d26152951a52894352875951d9b75105724eeae94b66eb4ab3924a94514a48e74a23324997714951a948c70747e7e747da8146533044b0db4047813ffc173fd6623f4b3b3e84ef3e5ee63c7e943c77b73a76bf39063b ++
      wordBlock 24 40 0x8e5fbb8ca66e8c58b88c57c389368988c72388c5fd887bea885d0b88569788557187e4e5875668860e3a85efb685c2d0859d1b84d90d8425b4832be482c3cb8216a0815efc8144307fe3e47f987a7f72c57e22fd7c62327beef87ba2e679eb9f77d48877d10873c12d71cf6871ce4271a6aa70b7926a9f41
theorem h1552_1 : d1552.checked b1552_1=true := by decide +kernel

def b1552_2 : List Nat := wordBlock 25 60 0x8d64d23e6a1058b95b4c5c9e562bcaf312fc85897bf6c44a1961f56e30fa6d986d3ecc2a8ab604fd4b01d0bd7f00b8bf34f25f879eaf1f36d78f76abad4515cab032e4ddd1724e96b90a9c5c7273ae3915170d26ab8693457b1ff2bd8b615a669eabc40653d9aca9db1e54dd398a69e62533c56a945871496242a4b08e50d926a864c4d43243ca0f74c506fdd2837b153efba29f7cdc4f0ae426b7039359cfc9a95204d24db26922413448029745214ba28fa522c392914329029b0 ++
      wordBlock 25 40 0xdb1542ed8a7cb6a9279b296a4d8d9d16c6656f62e811b0896cd8016eeba359b5cc2a5ae53ecd65e9eeb2d4cf586ae7aa4434d51b676a22c0f50ff63a86f9dd33d41e99a9bf492b87a47af7c1d6c7e0eb636fda20d7e607abb43ecd92fed6c97f635c1d5aad9e215675dd29b527f26e27993713c494039e488aa7206260
theorem h1552_2 : d1552.checked b1552_2=true := by decide +kernel

def b1552_3 : List Nat := wordBlock 26 60 0x83246a209ca95827280a066a00818983604508080e55fdfb30017ea97e5faa3ad7e2f915e571167955f49e547be79239d9e363de78d2a69e349a578b6529e156a6784cafdddc764774f0d9dd083b7741ea1dc3c6276c8661d921c67642209d9075c7613231d7148e743b399d0a255740bb55cfe7b673820a1ce073373349d9ccb93272cd511caaeb572a4fa5c9bd58724a031c89c1371d83f9c71ad4719d03dc6731a71880e5c30064709e755c278af706f77dbed5e06f362f1b74bed6dd2b1db6b114 ++
      wordBlock 26 40 0xac7c45eb1f111ac2a14e8da79f96303b2574aea956f63a52c07394afa2650fe438e752da39d2398e1763a377a778da6952326795884576220cf3086bb8c21aaa3d86a735e1a30e38640d2618e0f886233aa188bc485fa44a16d3c085a3f36168f3a856ba1214be7e842b0621068258419cc20ff6d583a7b820e2c0883830ee0d9c42
theorem h1552_3 : d1552.checked b1552_3=true := by decide +kernel

def b1552_4 : List Nat := wordBlock 26 8 0xc22333707abb3c1eaebaebd3b6bac605eeb1814ba17ff2b26188
theorem h1552_4 : d1552.checked b1552_4=true := by decide +kernel

def bad1552 : List Nat := ((b1552_0 ++ b1552_1) ++ (b1552_2 ++ (b1552_3 ++ b1552_4)))
theorem ok1552 : d1552.checked bad1552=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1552_0 h1552_1) (PointBits.Chart.checked_append _ h1552_2 (PointBits.Chart.checked_append _ h1552_3 h1552_4)))

def codes1554 : Array Nat := (wordBlock 8 60 0xa10ba1000065a10000650000a1000000a10000000000000000000000a10b0000a10ba1000065a10000650000a1000000a1000000000000000000 ++
      wordBlock 8 4 0xa10b).toArray
def d1554 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 2) (.low 2), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x74242040400000707424204040000 ++
      wordBlock 2 4 0x7).toArray.map (fun i => commands[i]!)⟩

def b1554_0 : List Nat := wordBlock 24 27 0xb821b2a7fb489ff1909216668d3bad8444547b62957470be70a0d02fe05e2532891da7061d8e711d6c121d210a17fa540f55570ed4470ec98f0ea40b07ee1d07e8c107be1907783501061700dd60008d18
theorem h1554_0 : d1554.checked b1554_0=true := by decide +kernel

def bad1554 : List Nat := b1554_0
theorem ok1554 : d1554.checked bad1554=true :=
  h1554_0

def codes1558 : Array Nat := (wordBlock 8 60 0xa1870000000b0000a187000087a100006987000087a1000069870000000b0000a1870000000b0000a187000087a100006987000087a100006987 ++
      wordBlock 8 4 0xb).toArray
def d1558 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .directed (.low 3) (.high 3), .empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 3 60 0x498494498483488483488494498494498483488483488 ++
      wordBlock 3 4 0x494).toArray.map (fun i => commands[i]!)⟩

def b1558_0 : List Nat := wordBlock 24 39 0x947c2f92df838e944a8b5af2847f25841bc07e98a57bbd1776604b748e3f6e98df6dc07930c12230be742ff0102e90e32e8fbd2b77122a03c4280ec628096a26c21c26c12724259c22593f1a34f01a2ce61a0f651794e91792ff16075514cd3b0e40120723070691ce055dc00249ec0170c200fb5f
theorem h1558_0 : d1558.checked b1558_0=true := by decide +kernel

def bad1558 : List Nat := b1558_0
theorem ok1558 : d1558.checked bad1558=true :=
  h1558_0

def codes1560 : Array Nat := (wordBlock 8 60 0x87870000a12d00008787000087a1000000a1000087a1000000a10000a12d000087870000a12d00008787000087a1000000a1000087a1000000a1 ++
      wordBlock 8 4 0xa12d).toArray
def d1560 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.high 3) (.low 3), .directed (.high 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x5a535a58545854535a535a58545854 ++
      wordBlock 2 4 0x53).toArray.map (fun i => commands[i]!)⟩

def b1560_0 : List Nat := wordBlock 23 60 0x3d1a14732468e63981c760438e83470bbf4d8ab71a8562350568675c98cea3c191c4f32365257d188aa2e41500b827ce524849a08f6bb9155141cdd6439b6f470bbf0dcd091961c02c59b0560f388f7670e71601cde283759186e9390dd0dc1b9ea83734206e5f10d4aa81a90b834ff5069fb90d3d881a767830740058b940b1664162a7c2c4d50583750b050014573c22b920391410717ca0df7e817d5602f2a2059a740807ec0e4a601c69e ++
      wordBlock 23 40 0xe3b19dc762778dea1ef8183dee83bb856475e0346b556fd6855dab7d0755cdfea05d8d375a8c7f0898dd72b1b9bf61b876c35b7d84c0f3010466005c0b82235703cc2b512c55a124aa18754d71029a61652d5d8a5a7dd41c74a830df4b62e096be1922f3aa39f9846ba9888ee5103cb21fac34
theorem h1560_0 : d1560.checked b1560_0=true := by decide +kernel

def b1560_1 : List Nat := wordBlock 24 32 0x91ff0c90cafe8ac90a8916b686740086714b865c748628f88628658627d286273f84fc4584ec318271ed8150d27b4d877aaab2791e747916557766e77765f277655f7764fd773e5676cfe276c7d87387a372f66a7270f9726b8f71dae971d9c3
theorem h1560_1 : d1560.checked b1560_1=true := by decide +kernel

def bad1560 : List Nat := (b1560_0 ++ b1560_1)
theorem ok1560 : d1560.checked bad1560=true :=
  (PointBits.Chart.checked_append _ h1560_0 h1560_1)

def codes1568 : Array Nat := (wordBlock 8 60 0x650000a1650000a1650000a1a10000a1a1000000a1000000a100000065000000650000a1650000a1650000a1a10000a1a1000000a1000000a1 ++
      wordBlock 8 4 0x65).toArray
def d1568 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x565252505054545656525250505454 ++
      wordBlock 2 4 0x56).toArray.map (fun i => commands[i]!)⟩

def b1568_0 : List Nat := wordBlock 24 33 0x943a6591cb498ca5738a66d282bd188272107ce5cc7b3cee77c79077a20c6eabb66e15a62fd59f2fbae82fb9f32c15ef2c038725ee3925eda6251d0b24ba8424a71f1d9150186ae71869c117f4dc16152016026f0f5f7c07c3d706836505c5c403425e
theorem h1568_0 : d1568.checked b1568_0=true := by decide +kernel

def bad1568 : List Nat := b1568_0
theorem ok1568 : d1568.checked bad1568=true :=
  h1568_0

def codes1570 : Array Nat := (wordBlock 8 60 0xb0000a10000c3000b0000a1a1000000000000a10b0000a10b00000ba100a1000000000ba100a100a1000000a10000000000000ba1000000a1 ++
      wordBlock 8 60 0xa10000c3000b0000a1a1000000000000a10b0000a10b00000ba100a1000000000ba100a100a1000000a10000000000000ba1000000a10000a10b ++
      wordBlock 8 8 0xa10b0000000b).toArray
def d1570 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.low 5) .zero, .directed (.low 1) (.high 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x565176505552525845584454555854 ++
      wordBlock 2 60 0x517650555252584558445455585452 ++
      wordBlock 2 8 0x5256).toArray.map (fun i => commands[i]!)⟩

def b1570_0 : List Nat := wordBlock 24 60 0x814c3a81474780c4697fd92c73d60a71c8e66d438c6a0ac767e62067354465fc5864ab4764a33d649329648871630174610d9c5ee82b5ee8275cafcc56a4da5510fb550fd54b1d094998c84996de491c2d48f58347d52547d2934173a13ff6bb39ebc934fbb531b76d31b6da2d02082d01132cd5d12c3f2e2b21072b198229021e272a4d1d833f1b9db31acd421968c718ba6814fdc914a7a70cf4e80c6bab0a713c0a66b5068499064a0700f1c600ca2e0079a7 ++
      wordBlock 24 40 0xcfe653c5bf2dc49e51c040b9bf0485bdb9efbc6fd7bad6ffbad451bab6d7bab429b94b4eb79247b2b535af5e57af5e56ad482ca7e7fca688f2a49b1ea2ee81a152ca9f40f39e1b249e15c89e00589dfafc9c46da9a0e91969f319492899492879067838c4e008c4d0b86c14d82c52282c3fc82ae5b82625e
theorem h1570_0 : d1570.checked b1570_0=true := by decide +kernel

def b1570_1 : List Nat := wordBlock 26 60 0x8d79e5633d28488f2b4a19f9d185be38a16f7bc8585cde1616a48565a5e159604834e58a01a6af800868dfbf7817b197d9e4ed9e78fe6f5e3f7d378b1279e2c3a978a0681e280ab73eb395ca676c70d2ffdc349b3706831dc19fa170622a5c187836c39a39adae5b6adedf1a7158d6695479963ac3650b5f581a3a46068e857e22db5f88b6560aa58582a95d5bb4d756ed34d431da150c76752d147f4b451f5242fe1490bf810d583a43560e0f2eee43cbbb8cd5a28135689f0d3b34e34ecd2ccfe654 ++
      wordBlock 26 5 0x2566a5094dafce5050a191aae123d4bb0
theorem h1570_1 : d1570.checked b1570_1=true := by decide +kernel

def bad1570 : List Nat := (b1570_0 ++ b1570_1)
theorem ok1570 : d1570.checked bad1570=true :=
  (PointBits.Chart.checked_append _ h1570_0 h1570_1)

end Seven.GateBits.Sparsebeta1betaPlan95
