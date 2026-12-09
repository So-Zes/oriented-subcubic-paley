module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan164

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2972 : Array Nat := (wordBlock 8 60 0xc3c32d2dc3c32d2dc3c32d2dc3c32d2dc3c30000c3c30000c3c30000c3c30000 ++
      wordBlock 8 4 0x0).toArray
def d2972 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 4), .directed (.low 4) (.low 1)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x5a5a5a5a50505050 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2972_0 : List Nat := wordBlock 22 60 0x957fda473d490ff1233d4f8bd86e1b303840aa61005d83dfc60ec75835c15ddd39749ce9bd2776c98f1adb346b63a1a14df68101da003367faad977eb65d9b18bc6062f15d87b4c59f79963b4a4a6e511b44c46381115d044469e1116a441fc31076a041afa0e96ad341ee8c73f62542a48c1a62238c488d6d2149e483b8120d8947e449040ce8101b20367c80d6e20207fc0813b0088880209a00797801b4e0045cc010af ++
      wordBlock 22 40 0xda0a8b68293d91a1762f65d6c4e75b075d5d56753445d1986b465edcef1db367dbcd9ef71c2ebc6ffd315278c5497f04affbfbce2f1814ba0b22e8204b34e8eccfcfb32feecc8ebafd31eb44afab953aabfcaaaefdaa0df8a8359a92d12a4b38271e2098dba262f409888f262178
theorem h2972_0 : d2972.checked b2972_0=true := by decide +kernel

def b2972_1 : List Nat := wordBlock 23 60 0xb2b9595d3dfeb8505d6e117aa44914952869172cd1fd599fe0593f5b027e9d84fad909e36593c607273e1fce0bb39a08a727c3fa4c67bc98923930a9f2608fe49743492dc291e59d236f5a46b3d485ae29011311d28d233cd2c5e5e1846723068e3e0d103c12d2881f2310309de06077bff6487f5e28f9aff1eae8c3a51a273e7d4e7cc99cd0c539835e730534e50739c8e2539187671dccae203a5c34f337df356f285ade4785bc4c9371da9 ++
      wordBlock 23 40 0xcee0d59db56b3a9476744c6ce867d9d09eb3a0db669252cd219599c28b2f48f65e85acbcf2d97952b1c01f629f26c330c582419b00ba3601372bf525d7e861afca415f93bebef7b57dcdbafb45b5e4c64bb8f1f71cb32d5a9a5aa45cb541116a7c02d3a77da72a3b4d46f697aeed24a5da1840
theorem h2972_1 : d2972.checked b2972_1=true := by decide +kernel

def b2972_2 : List Nat := wordBlock 24 60 0x87c2bb87c1f787c13387c06f87bfab87bee786d7a686052385f50f85b4bf7f64747f5e547e0c6e7e0baa7dc0207dbd107d7f037d7e3f7d2b567d2a107cb7fc7cb7387b7ac279ca81764da0764c18764b54764a9076281c7627587626947625d076250c762448762384755964753e98751e707187ca71870671864271857e7184ba7183f671833271167a7114f271142e71136a6faf4d6d69866d03b26ce38a69273769267369165f68d23b68d0b368cfef68cf2b ++
      wordBlock 24 40 0x9a79199a76099a40999a2efd99e3099970f59970319820f6981eaa9684c396833b9675839673fb95ebcc95eb0895c92f95c64893e0e093df5893122893008c9247df8f32d68f2fc68e05a08e03548ddd5e8ddbd68dbf508dbc408d92c88d92568cbd2c89c47689c22a880e87880dc3880cff880ab387c37f
theorem h2972_2 : d2972.checked b2972_2=true := by decide +kernel

def b2972_3 : List Nat := wordBlock 24 60 0xaaf82daaf769aaf6a5aaf5e1aaf51daabef4aabca8aa8865aa86ddaa8619aa8555aa4c1ca97680a732a7a7311fa710f7a6db71a68973a688afa687eba6859fa6759da65575a4e19ea4e016a4c780a4c6bca4c5f8a4c3aca47c78a47bb4a47af0a47a2ca47968a478a4a477e0a4260aa2be1ca2ae08a29922a2985ea2884aa26db8a24426a2429ea241daa24116a0a4ba9d8f569d8c469d1a3d9d19799cf4b99c39de9c38569c1d6d9c174d9beed69b0f519b0dc9 ++
      wordBlock 24 39 0xc777fbc73196c72e86c5daecc19a07beac1bbe1f58be1e94b77eb4b77df0b6edf5b6ec6db6eba9b6eae5b6c871b6c7adb6c6e9b6c625b6c561b6c49db6c3d9b69d9cb66d38b66a28b64f5cb64194b6400cb63f48b63e84b5f9b9b5deedb5bec5b4ed08b33c6cb32ed7b32d4fb1ea62aaf9b5aaf8f1
theorem h2972_3 : d2972.checked b2972_3=true := by decide +kernel

def bad2972 : List Nat := ((b2972_0 ++ b2972_1) ++ (b2972_2 ++ b2972_3))
theorem ok2972 : d2972.checked bad2972=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2972_0 h2972_1) (PointBits.Chart.checked_append _ h2972_2 h2972_3))

end Seven.GateBits.Sparsebeta1betaPlan164
