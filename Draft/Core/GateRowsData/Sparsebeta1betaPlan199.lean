module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan199

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3169 : Array Nat := (wordBlock 8 60 0xa3a3092ba381098181a3810981a381098100810081a381090000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x810081000000000000000000000000000000000000000000000000000000000000000081a3810981 ++
      wordBlock 8 8 0x0).toArray
def d3169 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x6cc68a4d14d14104d1000000000000000000000000 ++
      wordBlock 3 60 0x41000000000000000000000000268a ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3169_0 : List Nat := wordBlock 23 60 0x9d56c734da1e51407ca0a4592600523f8fa457b1482ec28b5eed07d5fa0df4c4021417e03faf92969bf61a3147a7627b66b782894890a2908e450560c9370f914697220c8e42448c83acbcf174a18a6e7313e7e61576495cc4916c7d22585a42dc2483ae60e5ddd171f6a2c45845531888813d10c6f4201dc83f5f10789370eaee61c225c343fb863c020c51bc16e7a82bccd053ac2099f241022ac1ad5b024f92009d660134480261f000007 ++
      wordBlock 23 40 0xf869d3f02827dfb72fbf499f79373eea3dbabd7b74582fe74235c81b5f75c07ec68ffd7d0bfabf85f55c9d6ab00ad146bf9754df2ab71e4ebb3c58d7f8a0ae313d88624cf4c462c97ffdb2fdf8e5c9514b52529694676cfe52546054a626914b4be292eea521b6ba422ef405f4e80257cf1693
theorem h3169_0 : d3169.checked b3169_0=true := by decide +kernel

def b3169_1 : List Nat := wordBlock 24 60 0x8b13d18a5d708a599c8a30548a259c8a1ba889fabc89f004891be0886e2488636c883d2488388c882dd487faa186cc1c86abf486a13c86968486765c866ba48660ec8640c485d8bd85c97785c95985c94a84e9c484df0c84b8c484b42c84a97483d17c82c10682bc6e82118981e6a981d38581d13981a65981345580e56980d86580ba8980a519807a39805e0e7fa7bd7f23397f18817f0dc97ef8597ee2e97ed8317eb8097ea2997c7f607c7f427c7f337c6161 ++
      wordBlock 24 40 0x98cd01988b299875b9985a62969e199688a99636bd9632e9961d7996080995fd5195f29995dd2995bd01959cd9958769957cb194937b94936c9493309461a294283f93a54492ef0c9265f791e31491b7f2904b829011529000bc8fdbba8e5eb48e3e8c8e1e648dfe3c8d126c8ced6a8ce8d28c1e278c0674
theorem h3169_1 : d3169.checked b3169_1=true := by decide +kernel

def b3169_2 : List Nat := wordBlock 24 60 0xaddcc2adbcabadbc9aada72aad67a9ad5cf1ad46b2ad3211ad31ecad2759ace63aacd9ddacc6e1ac30a4ac25c3ab9a94aa792ca997eba9619fa8cdcba8b6fca8629ba6f4cca6a06ba69c97a551e7a5329ca527e4a4fd04a4f24ca491d4a3e5baa38542a36f80a26e40a25922a1b6a0a08ef8a0615aa04ea89e47b09da8a29d730a9d52e29d3d729cdcfa9cca489cc7fc9c7c829b08629a9d3b999bfb9999af998c699976f999250d992139990bc998f65998e0e9 ++
      wordBlock 24 40 0xc204d9c162bcc1226cbf56c7bd9e0cbd9bc0bd9b87bd4fc1bc8fd6bb70a4ba6f64ba6d18ba01feb937deb8ccaeb70a7eb706aab70660b5fefab4fba8b478adb465b1b44f72b3eefab3cfa1b3c275b2c2dab2b67db2ae39b0ec09b0d425b0cb12af321daf29d9af11f5aef1cdaed1c7aed1a5ae125aade5d5
theorem h3169_2 : d3169.checked b3169_2=true := by decide +kernel

def b3169_3 : List Nat := wordBlock 24 60 0xd82fcfd7dde3d7da0fd7d9f1d7c49fd7af2fd7a477d799bfd7844fd76427d743ffd72e8fd723d7d6a6e3d5f9f8d43941d4356dd35f18d2f7b1d1f2a8d1b878d182e0ce9490ce8ff8ce8fdacde69ccdad4dccba9ccbed5acbc27acbaf56cbad0acb822acac13acab436ca965aca80eaca560aca3563c9a16cc8ff0ac8f452c8e99ac8d42ac8bebac8b402c893dac87e6ac77f88c625abc610bac5e5dac5d2b6c5d082c5d06ac5a58ac467d1c46339c44344c34204 ++
      wordBlock 24 40 0xe4612ae4403ee43586e35dc6e2b3a6e2a8eee282a6e27e0ee27356e23633e1119ee0f176e0e6bee0dc06e0bbdee0b126e0a66ee08646dfeed6df2f46df248edefe46def9d0def9aedeeef6de3d73dc41c8db79d7db338fdb1e1fdacc33dac85fdab2efda9d7fda880fda7427da324fda1cdfd9ed3fd8453f
theorem h3169_3 : d3169.checked b3169_3=true := by decide +kernel

def b3169_4 : List Nat := wordBlock 24 3 0xe4e433e475d6e46b1e
theorem h3169_4 : d3169.checked b3169_4=true := by decide +kernel

def bad3169 : List Nat := ((b3169_0 ++ b3169_1) ++ (b3169_2 ++ (b3169_3 ++ b3169_4)))
theorem ok3169 : d3169.checked bad3169=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h3169_0 h3169_1) (PointBits.Chart.checked_append _ h3169_2 (PointBits.Chart.checked_append _ h3169_3 h3169_4)))

end Seven.GateBits.Sparsebeta1betaPlan199
