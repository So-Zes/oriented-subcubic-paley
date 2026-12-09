module

public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers12

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row361_addresses : Array Nat := (wordBlock 8 60 0xede18a9fbdef8bcca1accedba291aec6e3afe7d3f8f1d0e5d1e6f2daa7a6ecbc9394d78db1999adea8a9c5f7b3b48ea48687cbb6b5a5b28180c09596 ++
      wordBlock 8 60 0xdcf3d2f4888ca0bef0e8f5e99cbae2bb97b87e8f90bfc1c29bd692b0c7e4d4ead583d8ee84b7d9989d9edddf89ebe0aa85abc3cdc47fb9c8c982f6ca ++
      wordBlock 8 60 0x5d5e3271111c463c484963436436052e663a68697644771e0618191a1f61122a2b2c387a135400250c0d0e3174074c01266c026e0b4e175c29a3adcf ++
      wordBlock 8 60 0x726a6b1d573f6d7b6f702051032d6539044a5f4b3567150a1673404d4f50375a752434563e58597c417d300f1b453b107952532f471427286062425b ++
      wordBlock 8 9 0x82109782233553d23).toArray

theorem row361_length : List.length (alpha1betaModes.m1066.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1066).kinds)) = 249 := by decide +kernel

theorem row361_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1066).kinds (stencil GateBits.models[3]! 361).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1066.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1066).kinds)) beta1betaModes.m361.bad row361_addresses 0 100 = true := by decide +kernel

theorem row361_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1066).kinds (stencil GateBits.models[3]! 361).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1066.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1066).kinds)) beta1betaModes.m361.bad row361_addresses 100 100 = true := by decide +kernel

theorem row361_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1066).kinds (stencil GateBits.models[3]! 361).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1066.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1066).kinds)) beta1betaModes.m361.bad row361_addresses 200 49 = true := by decide +kernel

theorem row361 : Transfer.Receipt (stencil GateBits.models[10]! 1066) (stencil GateBits.models[3]! 361)
    (alpha1betaModes.m1066.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1066).kinds)) beta1betaModes.m361.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩,row361_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row361_window0 row361_window1) row361_window2)
  rw [row361_length]
  exact h

def row362_addresses : Array Nat := (wordBlock 11 60 0x8c718ac9b1f63d129c3387642c817bb8a716d11facc0a8ec9592553720e466643b6532519549592ecad96b2c92ce65cd39b7accbd974f0ab2e81d0c41ae0cc5983a97556ea82b72636c69c0b82b68fd22b37d ++
      wordBlock 11 60 0xacb36e414839bd22244c608c2c75a549b697271a649e69ad3a4ec6b8db1b1a8b528631ca38b536a95926cc788eefa9aab565f71f23dd156aed62ac485909662204ea6fcf0a62ced6b6d726fc8b914fb9a2b46 ++
      wordBlock 11 60 0x954f39e7bd09592ae0a41582cf45e95bc839076984d87d2f51eac23848ecaa63d97b4ce22bcf4abd40214c2a6daf6dee4d0a090be1837178af1a03c08a5abda34c6a9a91be3841e83f1d63b5068691e63d536 ++
      wordBlock 11 60 0x6d166acdd5f75f02a04ccdb7cbea09c129f506e0d4fc8450867fc2884ee95d342e85b01a02d4f708e166338871312e77582aa4e39c7b97730c1dcf39f901206adba7750dfdc03c7790c1205c0c6a12a5e63cd ++
      wordBlock 11 60 0xa87441ba4459d15be234e96b2de9e04499893aebf4a07833b1d144f9e3616283ad8b13d6c53b48bb406c6d028bcd9ddd3e390d37284d9996b21df6d446dd10a7256c9cadbe734e7add5b5f250aa170e2b3d68 ++
      wordBlock 11 60 0xa7ec65a0da191d0f2714e3a1b439fb443a25521fd447a29529fdd4b7ff1368bd558015599b3d780914e79d28ab92b59bd5d678f7a12c5b9fb4ceb14b184d0d63ed37acd0d9f643da1f501b64bda834461f542 ++
      wordBlock 11 60 0xad55ad913426e6fc65f546b53241a1cbf6eefe2615b266ad81c63fc98f542dbca471aeae014cab76eb265bb082f33adfbb176f0ca6adc69acee1b5be697367a1d4e1974f9e5dcbcb4167e48c9f95f2c25a3eb ++
      wordBlock 11 60 0x5ff65ec1d638e8c06dcb02a34f128cd1b6c2c0e8e5846c936a9cd07a714229d47fa77376d22fc5fb3464c4a1945296573e5a7ada65b3407795a64653eb3967647ca394d2ca59b6a96f0e67031877b43246cb8 ++
      wordBlock 11 60 0xa3d47d89594626d3daf35f7972a1b136381d03e0852f822f7d8a3c39f3706b05c083370ab0dc3b92cfae43e062b4d2e55cba64c5a7f4cf8594f2b9cf7620c458e33269326999b5d5fcce59d4658cd19ecac68 ++
      wordBlock 11 60 0xb1ed96c759067ac3ec8dc567f5368eb08612cd1c1d4eb6d48290d81a44f2a91ca78b53e292525650de5cb305a4d14a79306a4ee7694bd8a551558758c766dd5be3a4a56eba2ccf6b174b1dac5fa07649ddb70 ++
      wordBlock 11 60 0x9876cebcbfd807061dcc339af71df457aaf6f76104fba635f2bed7f6f6d6ac042b62f7321bd71ae56d58530ba5cc32a8bbe64f24ddfb92726e51cadb87a6ced86be17c53bdce5c4b0f56a64586992e8ec4589 ++
      wordBlock 11 60 0xb4f6a1b346e9a765ad53f26476ad805168991ced6326b5b249ff554a6b6b9fbc44a27526d7c4880313a8c5578a91723f43fb616c6d15a3ae8d22bac99b7aeda693f05f15d9bb4c15f35dde4c0d7e75e1bc3f9 ++
      wordBlock 11 60 0x741fc6a11146444919a342288d48981b07c324c022555421559919476108459f01187c4f91f311c234909222c812024a7a4f69f13e84b0942584b92633e914132d30e4abc80af4b4afbea2af5b4cd1e28c64 ++
      wordBlock 11 60 0x16809c140292ae5112026f010b5c0629c16003ccc99a0260594f81927e011248095903446900d0205d94f2150281680b81a59a5c002a480560703b28b29c6252aa8f20e2f49f1e85a00c56b07b03c42d06039 ++
      wordBlock 11 60 0x24e4a0949a04e64088190432056cae0071c2b28f100b01c9055a012484054988181b800c1602d05cbb4ae8be0640cc1a15e0760f01eaef2c25d41f8400829883016252673d0a043088114b29e509813427167 ++
      wordBlock 11 60 0x4dc1f03e87e558340400811043550808610e220c08d611e240488d82602604c89a55c36c398740ea32c8410921453cc88e0218434872bf2646491e1d83c21648a91622e6508d11b2389a0cc1232484953519d ++
      wordBlock 11 60 0x57c3010e0e72c081d771d9580b0565acc39c99d61197586095380c3188b4569151402a656229a58a368aa9663b82c96306a5362cd63956572ae8361a326a8fc032c9014a74088770f01e4a1add136330fa1bb ++
      wordBlock 11 60 0x1d41bc5b9e034e2fd0d97b2f8a9d542054bc8192fa604c23086b9d125c98c5520825e990ce183510364c322d55a74932a66540a84652584b23b0d10b5276508a514d2b4aec3296952a7555e02426e9b4d2abd ++
      wordBlock 11 60 0x1147bca391d1447fc8f20023e480e39630d2a60589384e24e54605d2a8a40e41db4e4075742e945c8bd29aeb5d43a1782f15e618456af23a6008359ba5d89692d9590da7745e0c619e37d2e0a71cc80ce625d ++
      wordBlock 11 60 0xc6190180701764f0f327759e6ac9e9e70a01e8629453d8a096a9b4138338fb1bc13a27c6e9f93867e06f1fa3f6714e20a61ca808e586615c3a5051d715e82c370b63bc698ef8a03f844033a960d0ac93c146 ++
      wordBlock 11 60 0x1da838bd1be0aeb807ca260b0b84af9932e85fd710fd30a8a0e02e3316638cb0ef2da84cd49c15c8b94a81fe2d466d34a97486910c1287456b99162e72a454d2b2575b2b68c78223425ad5809e3ee53083292 ++
      wordBlock 11 60 0x41eb6028a832fc2107d8fc47c149420891fc8a47f97708e9e4bc09212614d4289450c254dba2a20016d1b99e2dc858b7a4b3d4930f5a4e54c935279484a09482a0f74a26e00f801042b6d6e2ab5bc3356f9d6 ++
      wordBlock 11 60 0x392080000eb0543c09d17142e91d3b1aa09e5013f9b14fc6cca0a805026c87c055292a24dc8565141708294b30e8c12a28d3846214705e2b0a44e505f0c45a14a1d40464d9359a44d8b507a9794446d4dea38 ++
      wordBlock 11 60 0x5526d8642241f4611139bf1423908c18a3fa8d9589c61524b0c6a3939a4b51d13332a8f4ed1341dc5b1089a84241c4609e9360741069e41e8884230ab4122b1512a34e89d552ace5486315aab657028c952b7 ++
      wordBlock 11 45 0x2461e2861250ba05e7d4520a51e48641a8364340dcd60383da34c7110f46238c542042562e0f18b91e65c90f1ad43a6bcb9a1f4406b8418c71ec5f4f7223).toArray

theorem row362_length : List.length (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) = 1485 := by decide +kernel

theorem row362_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 0 100 = true := by decide +kernel

theorem row362_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 100 100 = true := by decide +kernel

theorem row362_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 200 87 = true := by decide +kernel

theorem row362_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 287 70 = true := by decide +kernel

theorem row362_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 357 59 = true := by decide +kernel

theorem row362_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 416 53 = true := by decide +kernel

theorem row362_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 469 48 = true := by decide +kernel

theorem row362_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 517 44 = true := by decide +kernel

theorem row362_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 561 41 = true := by decide +kernel

theorem row362_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 602 39 = true := by decide +kernel

theorem row362_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 641 36 = true := by decide +kernel

theorem row362_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 677 35 = true := by decide +kernel

theorem row362_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 712 33 = true := by decide +kernel

theorem row362_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 745 32 = true := by decide +kernel

theorem row362_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 777 30 = true := by decide +kernel

theorem row362_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 807 29 = true := by decide +kernel

theorem row362_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 836 28 = true := by decide +kernel

theorem row362_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 864 28 = true := by decide +kernel

theorem row362_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 892 27 = true := by decide +kernel

theorem row362_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 919 26 = true := by decide +kernel

theorem row362_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 945 25 = true := by decide +kernel

theorem row362_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 970 25 = true := by decide +kernel

theorem row362_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 995 24 = true := by decide +kernel

theorem row362_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1019 23 = true := by decide +kernel

theorem row362_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1042 23 = true := by decide +kernel

theorem row362_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1065 22 = true := by decide +kernel

theorem row362_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1087 22 = true := by decide +kernel

theorem row362_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1109 22 = true := by decide +kernel

theorem row362_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1131 21 = true := by decide +kernel

theorem row362_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1152 21 = true := by decide +kernel

theorem row362_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1173 20 = true := by decide +kernel

theorem row362_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1193 20 = true := by decide +kernel

theorem row362_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1213 20 = true := by decide +kernel

theorem row362_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1233 19 = true := by decide +kernel

theorem row362_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1252 19 = true := by decide +kernel

theorem row362_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1271 19 = true := by decide +kernel

theorem row362_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1290 19 = true := by decide +kernel

theorem row362_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1309 18 = true := by decide +kernel

theorem row362_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1327 18 = true := by decide +kernel

theorem row362_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1345 18 = true := by decide +kernel

theorem row362_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1363 18 = true := by decide +kernel

theorem row362_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1381 17 = true := by decide +kernel

theorem row362_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1398 17 = true := by decide +kernel

theorem row362_window43 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1415 17 = true := by decide +kernel

theorem row362_window44 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1432 17 = true := by decide +kernel

theorem row362_window45 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1449 17 = true := by decide +kernel

theorem row362_window46 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1466 16 = true := by decide +kernel

theorem row362_window47 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1069).kinds (stencil GateBits.models[3]! 362).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad row362_addresses 1482 3 = true := by decide +kernel

theorem row362 : Transfer.Receipt (stencil GateBits.models[10]! 1069) (stencil GateBits.models[3]! 362)
    (alpha1betaModes.m1069.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1069).kinds)) beta1betaModes.m362.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩,row362_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row362_window0 row362_window1) row362_window2) row362_window3) row362_window4) row362_window5) row362_window6) row362_window7) row362_window8) row362_window9) row362_window10) row362_window11) row362_window12) row362_window13) row362_window14) row362_window15) row362_window16) row362_window17) row362_window18) row362_window19) row362_window20) row362_window21) row362_window22) row362_window23) row362_window24) row362_window25) row362_window26) row362_window27) row362_window28) row362_window29) row362_window30) row362_window31) row362_window32) row362_window33) row362_window34) row362_window35) row362_window36) row362_window37) row362_window38) row362_window39) row362_window40) row362_window41) row362_window42) row362_window43) row362_window44) row362_window45) row362_window46) row362_window47)
  rw [row362_length]
  exact h

end Seven.GateSheet.beta1betaTransfers12
