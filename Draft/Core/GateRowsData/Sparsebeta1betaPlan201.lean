module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan201

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3171 : Array Nat := (wordBlock 8 60 0xa3810981a3000900a300090081818181a3a32b09a3a32b0981008100000000000000000000000000000000000000000000a300000000000000000000 ++
      wordBlock 8 60 0xa3810981 ++
      wordBlock 8 8 0x0).toArray
def d3171 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x29a218218492263263410000000000000000040000000 ++
      wordBlock 3 60 0x29a ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3171_0 : List Nat := wordBlock 24 60 0x52687a51d0d35175c950e5154f01234af0284aeb904a687149b6fc49467048a4aa47f9ee44699e4461f64215e0416f0640e5dd3fce9139e91739e8f939d60239d5f339c9c239c99537998433ff8b33f7e331054e2a1c642a17cc28e39328730727f3e625ec95214aa121427721377d2012741a2ada1a21aa1814c5173c0016ccec1646f010ec7810cde810c1a80fcefe0f3e4a0e40010dfbcd08c1a608ac0d088ca907f5020769ba06fddf06532305da12052552 ++
      wordBlock 24 40 0x80fed680dc3980d86580a5198068c67f4fb17e9bde7e91267e1b3e7e10867dc5657dbdbd7d85157d7a767c61617c0a0975640e7554ae744c8a741f8773c3a773aa4a71cfb77181826b136a6b072a6885836793bb62f1c762dea361af3c60a8bd6022c1601f945bd2005bc8d05ac84959bb9057d79e5287de
theorem h3171_0 : d3171.checked b3171_0=true := by decide +kernel

def b3171_1 : List Nat := wordBlock 24 60 0x98cd01988b29986fdb97e60297cf1397aeeb976e9b9743bb9688a995367a9532a695165294eb7b9461a293a5449339d292f2e092f0949287a791e3149177a28ffa5a8fb9468fb4ae8e5eb48df3428cb6838c1e278c06748b9b028b74208b3eb18b09198b00ad8af3808ae8f18a1df48a1ba889fabc89c76089b12c892f04879aed85d8bd859780858210852c508516e084df0c8435f184315984005983eac0832c1d82b33e822722818a2e8149c5812815810975 ++
      wordBlock 24 40 0xabf02bab9a94ab5a1baa7b78aa76e0a959f7a8a537a86e17a86a43a6829fa551e7a527e4a4e76ba491d4a4515ba3ea52a3e67ea38542a30450a25922a1d830a1a750a0837ca01a98a012f09e47b09da8a29d27b09c89549c7c829bfb909bc7d39b59939b334b9b131a9af2f29adcbe9ac81b9a1c9298d199
theorem h3171_1 : d3171.checked b3171_1=true := by decide +kernel

def b3171_2 : List Nat := wordBlock 24 60 0xc5dcbcc5d824c5a724c45a09c3d814c3cdedc330f9c2abf4c2a5a1c20f91c15740c0ee5cc0e6b4c042a9c037f1bfc209bfb751bf307fbf2141be285bbdfb74bccf54bc9b3cbc5a3ebc2cfcbc06b4bbc42ebb9b84b94344b90f4ab8d82ab8d456b8a27cb88254b84204b81724b5c652b5bee4b56a72b5517eb4bb6eb478adb465b1b4540ab45036b3eefab3cfa1b3c649b3c3fdb2c2dab2b67db2b085b2abedaf321dae125aad5cf1ace63aacd9ddacc6e1ac30a4 ++
      wordBlock 24 40 0xd99533d82fcfd80ae7d8033fd7ca97d6a6e3d69254d5f9f8d54ff1d4e0f8d4cf51d3a331d38cfdd31ec8d30ad5d1a180d1606cd15bd4cfa990cf9a68cf7351cf5de1cf0821cef2b1cdefcccdc691cd4228cce57cccafe4cca778cc8fbccab80acab436ca80eaca2dbbc941b8c77f88c75663c625abc5e5da
theorem h3171_2 : d3171.checked b3171_2=true := by decide +kernel

def b3171_3 : List Nat := wordBlock 24 24 0xe4eeebe4cec3e4b88fe46376e4612ae4403ee3f863e34e76e1c1d3dfeed6df248edf124bdf0e77def223de3d73de307add719fdc6378db8f47db6d97db4ef7da78bfda7427da324f
theorem h3171_3 : d3171.checked b3171_3=true := by decide +kernel

def bad3171 : List Nat := ((b3171_0 ++ b3171_1) ++ (b3171_2 ++ b3171_3))
theorem ok3171 : d3171.checked bad3171=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h3171_0 h3171_1) (PointBits.Chart.checked_append _ h3171_2 h3171_3))

end Seven.GateBits.Sparsebeta1betaPlan201
