module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F652

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs041F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1621646000, 0xc746210, 0xaacc420, 0x1ab3f4b239,
   0x1599a88000, 0x18ea8cf409, 0x1499087c18, 0x1931e86000,
   0x17abd05000, 0x17eb90b236, 0x17d1b0b230, 0xd598808]

def area0 : Nat := 0x7ff8da6db6ebfae73d8d659475ebdbffb7f6319ed77ffcffef7d9fb69edabfc16d9ad600005b4dbd29f6fff8fb67fdbffe8f59630dffff9f765fa9e5947dffdb7fb1fee7fe7b5fdf7df7ef85b4ee7fffef7ff89ec437dffaafbbfff2fed3edeffffef6f97b4feffffff7ffa9ec437dbfeaff9fffefef3edef7fffe759eb6deddd07765fade0001db75bdf907ef7eebe7fdbd8f4d30000ff7510de734000dd771cd7b7710dc22575ddd7534d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcba0a51, 0x1498f86625, 0x1a245de8ab, 0xa8d0428,
   0x1721c89203, 0x1ab2285010, 0x1531e8ca39, 0xaccd418,
   0x1931e85000, 0x17a2647820, 0x1621a89239, 0x1a31247208]

def area1 : Nat := 0xfd87f7b5d552413d82f6b7799f69ff955e5fda6fff5bc7f69fbedd2b8a6bafb2d880005081d23bbed923608ad2bdbebffbfffa7f4df7e29ab6cfef7b08c5b4dffed235fd7ff7db7fbfe6901109da6d2d30002b586309f598b690416d619485905b79f9c46705f540002fc12d410805b0ffd41206bd167059c7e71cb6a8028a6aabab2cfef7b08c8929aeec237b5fc639a6fadab486f73df7cab2348ae3b5691f33cffcda6b8cfff75bccf31

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x14d9047230, 0x182bc0cc20, 0x15999c6e18, 0xc75a892,
   0x18ea8cf42d, 0x1558c41000, 0x1559841006, 0x17eb902006,
   0x1762cc700b, 0x1621645418, 0x18eb90be08, 0x1ab1e84410]

def area2 : Nat := 0x96d0df402405c4d6f400094245f4025357d4250cf48140df40a23ffd2ca0348c414290da67b6d0ec33598e26ef9cb24ffc00010017f5c0000613fd759451c57b5c714e71b65159540002a2ab492ca07cce73c000be6eb690693d4f6e3aef92b28f48b6dedb76358000f7dfdc7200a5b5e35dd76f75ec97a05adb7b00ec436b3a2da8617fdf88621cdeb7e35cf73ee7b0913ed30a235bd5f4478cc6357d1dd671cd5b5771dcf37671db647bc

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1659c87820, 0x17628c9e20, 0x17d1fcb230, 0x19bc75447a,
   0x1ab1882000, 0x1971e82002, 0x13d0c41807, 0x1ab3516607,
   0x14b9046016, 0x13d0c46023, 0x16326cc659, 0x1ab4013e59]

def area3 : Nat := 0xfd646106d6494047300007388f582d419ca67305384f6cf50080329adb6e29a00021aa00001ba8a6a19a06a9002d92e29a184369adb6e29a5fd17f759457f7ca6d0d316d9653d96e69ac42672a652734fe43796da38bbefe51f14f34aadea64a7b4f1840610df7710dfff5ff5dd77ffd6a5714db6f7651dd7771d794273ace77a4adff45b4f7bf7bdab4b9cff7fe433effff5a0000000000314de435845230b9cf611714d20008c2000394d

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x17a24c3e00, 0x1721c47e08, 0x1762ac6810, 0x155a087010,
   0x1a33d0d415, 0xc990428, 0xd58d449, 0x1499443000,
   0x1973d4e400, 0x1a21a89202, 0x1529241003, 0x182bd04004]

def area4 : Nat := 0xffdd5b01480960169000041095a41ec05a6d29d4b05fdbdf20e98d2000024223ef0c21f7b85b4beaadae26d8ca57f9ad2271455b416d2d6216c000014915b492c852062c15b414d3df569019000000b600a28e69000120808201826b39c610801b600698520000242216d000096b05b49c8a5ac06d04a416925220218c20000242216d0c2100005b49c885a42250c211292c2296cc5201480000000008200005a01080422928c4a214805b2

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1931641a05, 0x162210b207, 0x14913c6808, 0x18ebd0400c,
   0x1681e8620e, 0x197311660e, 0x1519f87210, 0x182a4cb018,
   0x17a188841c, 0x1721e8c226]

def area5 : Nat := 0xcc00000a40000000012000000000a4125002500200841270a48290a080084000009a200001922800000a20a822308ae6a4850a9a0a4230c8630882cb6239e0a5b35c625ab9e7bcbf7e4010298000270da638000db6639e1a1e11d621a79d630a30ce85290a0a4294c8630882000219e2a5b35ce25a90e38cbf7e4cd08020a4250da6389a2900619e1a5f35d625ad2f38cbf7e00001900000591fedd00590047b1501659166184912008791

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F652

namespace Seven.GateStar.Bank

theorem r002041243 : AllLabels ⟨0,0,2⟩ ⟨0,4,1⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs002N.fits Hubs041F.fits Hubs243F.fits Hubs002N.sound Hubs041F.sound Hubs243F.sound Joint.F652.complete.read

end Seven.GateStar.Bank
