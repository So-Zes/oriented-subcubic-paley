module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan168

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2988 : Array Nat := (wordBlock 8 60 0xc3c32d65c3c32d65c3c32d65c3c32d6500c3000000c3000000c3000000c30000 ++
      wordBlock 8 4 0x0).toArray
def d2988 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 4), .directed (.high 2) (.low 2), .directed (.low 4) (.low 1)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x5e5e5e5e10101010 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2988_0 : List Nat := wordBlock 24 60 0x4c9c5e4679a5466991466435465ed9456ea4455e904559344553d84530a0425a9d4001003ffba43ff6483feb903dfc343c3dee3bef123be45a3bd4463bceea391f5a379fa935c76d2e98fc2de1132d92372d877f2d776b2d720f2ac2da28b55028a53c289fe0289a8428774c2348072342ab233d4f23329722600221433b1ae6b01776ba16d15a16cbfe16c6a216bbea155d9511b9a811b44c11aef011a43810a4800d07ba0cf7a60cf24a0cecee0b47bd08e8b2 ++
      wordBlock 24 40 0x87d45786edda85569384c083828829809b437fbf907f74887e07d67d876f7d67507a790079e85d78867c783b7477b588762e3c72b4ae728f2a71888e6fbb8d6e1ed16b762e6a2f5b6882726300575e9a7c5a448b58a77b5259fd5254a1524f4552448d5144d550e9005043a0503e445038e8502e304ecf80
theorem h2988_0 : d2988.checked b2988_0=true := by decide +kernel

def b2988_1 : List Nat := wordBlock 24 53 0xc78e2fc7331ec6b256c525e6c13b98beb85bbe27c4bbfa6fba72fcb926d1b8dbc9b77a1cb6ce91b35a48b31a2bb2138faebf26ac2699ac0115aafa79aaba5ca922c7a4ddcaa48d50a3a146a20f8ca1797c9dcfa69daa229d4f119ca3869c78899c2d819ad14d9a3b3d9a20499772719731f99711ee9680ef9660d79620a0955a3b93a2dc930ccc9044008f73268f4da28e47068e01088dc0d88bb3a088b56e
theorem h2988_1 : d2988.checked b2988_1=true := by decide +kernel

def bad2988 : List Nat := (b2988_0 ++ b2988_1)
theorem ok2988 : d2988.checked bad2988=true :=
  (PointBits.Chart.checked_append _ h2988_0 h2988_1)

def codes3001 : Array Nat := (wordBlock 8 60 0x8100810081a3812b81a38109a3810981a3000900a3810981a38109818100000000000000000000000000000000810000000000000081000000000000 ++
      wordBlock 8 60 0x81a3812b ++
      wordBlock 8 8 0x81008100).toArray
def d3001 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.low 5), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x2082cc2ca651610651651200000000000040000040000 ++
      wordBlock 3 60 0x2cc ++
      wordBlock 3 8 0x208).toArray.map (fun i => commands[i]!)⟩

def b3001_0 : List Nat := wordBlock 23 60 0x8b88e5129b22120c23d07e978fafaeda129af2dbb5bad76b045ed5ea1daad2fb448705b50d8b676d16b65a2d681c5a4f98abfa4946899a8b10b515a6e9d188d39f3da6d71f4da9a68f4d7d0b70d9d287a3a261473dad8e79711cbd4a3869005f97a0bf10a17b1142f5a805b0ef0b471216898c2843f84b1ca082f1510599220371c405bd87d2710f64921ec48c2850384b1fb0490f308f6d411c2882127304243b084514107e8c20f5b041d3e ++
      wordBlock 23 40 0xbd3bb97a6822f35345e6470bcc58177f736e517cd6b086ace06d4813d69002ed1c259a37b83452eb6885aed109119cf86139c5e272639ce40789c77c137f96e6fdc84dfa879775b32c2b064d24e498474930141206632408f247aa888f5079193f2a31bdf4624ea8bd88517926a2e58345c66e
theorem h3001_0 : d3001.checked b3001_0=true := by decide +kernel

def b3001_1 : List Nat := wordBlock 24 60 0x85614d855f018520fd851eb1839f1d8146b581111d803d09803871801a957ffa6d7fdef67fa6f97f335d7e91d17e58657e54917e383d7e34697d4eb97cb8a97b6a1579dd8779d9b3797257796e8378bc0678b76e783b667836ce7805be78037277c56e77c32276fe9176fe7376fe64765d05765ce7765cd87519ed7519cf7519c073354973352b73351c6f39106f03786722a366b77361c1b961bde5618ce5618911609f8d6069f560655d5ecfa05ec0ec5eba30 ++
      wordBlock 24 40 0xbb1922bb154ea94797a8dc67a8d337a1c83ca13ce4a1353c9b11929ad1429ab4ee9aad469a7b829a5daf9a45ea985cae97d21a978d3297889a97579a97530297308e95ed7694d84e9408d2927e7791fdd791f93f8b3ded8b1dc5892a9589216588e5ad88b3c088a55d87fe7587686586c6d9863c458583c1
theorem h3001_1 : d3001.checked b3001_1=true := by decide +kernel

def b3001_2 : List Nat := wordBlock 24 60 0xdbd9a8dbd510db8c37db569fdaf5e1da828bda7df3da6017da3fefd9ec7bd97901d978dfd8d775d8d753d89de7d89a13d87dbfd879ebd7945dd7943bd6fe2bd5afb9d5af97d30188d2fcf0d28f91d280e8d27c50cce4b8ccc490cbb86ecad160cac830ca8c78ca4c28ca1b5bc9b02bc9a6fbc9a540c90f6dc90f30c86de1c86da4c7e310c72ac9c72a8cc70818c705ccc6c7c8c6c57cc54625c545e8c1e18fc1df43c1a13fc19ef3c185c1bb8452bb807ebb3118 ++
      wordBlock 24 25 0xe4ed63e4ad13e490bfe48917e45753e421bbe36f62e2e40ae2dc62e294cfe2387fe1adfce1adebe16903e1646be1336be12ed3e10c70e10c5fdfc958dfc947deb41fdde4b4dde4a3dc5a48
theorem h3001_2 : d3001.checked b3001_2=true := by decide +kernel

def bad3001 : List Nat := (b3001_0 ++ (b3001_1 ++ b3001_2))
theorem ok3001 : d3001.checked bad3001=true :=
  (PointBits.Chart.checked_append _ h3001_0 (PointBits.Chart.checked_append _ h3001_1 h3001_2))

end Seven.GateBits.Sparsebeta1betaPlan168
