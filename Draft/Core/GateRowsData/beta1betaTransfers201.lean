module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers201

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5590_addresses : Array Nat := (wordBlock 10 60 0x601816298c62d8d63d8e6419164d92625886118561d8655957561595695b5715d5795f581615a96e5ad6f5a1695b56c5c1765c5775d5725cd745e97d5ed7c5f9785fd79589635916559967 ++
      wordBlock 10 60 0x751d5729cb721c9719c7739cf731cd6a5a86adaa6e1b96edba6f5bc6fdc16f9c06bdae6b5ac6c1b16cdb76d1b56c9b66559465d966799f685a068da269da5699a46659866d9a6719d60983 ++
      wordBlock 10 60 0x7c1f17c9f37d1f57d9f77e1f97e9fb7f1fd802017fa027fe0381a0881e0981205759d7761d97b9ef771dd769db781de789e177de3791e5799e77a1ea7a5eb7b1ed709c3711c5741d2745d3 ++
      wordBlock 10 60 0x1f87f200812088321884214872288b220892308d1e0791c8731d0751d8771786017c611a86b1b06d1c46e1c06f188631a46619c68190651605916c5a1745c1585713c4e1445014c5215454 ++
      wordBlock 10 60 0x2bcae2ecbc2e0bd2e4ba2fcbe304c030cc231cc5318c42ccb22d4b42dcb62a4a82acaa2b4ac294a429ca628ca22389023c912509524893258972709d260992689b278a02849f1f07a1f47b ++
      wordBlock 10 60 0x4511539ce63a4e838ce2394e43ecfd3e8fc3fcfe3b8ef3acea3b4ec3c0f13e4f33e0f23d4f73d8f432cca324c8354d4364da358db35cd8374df370de384e033cce334cc344d034cd22c4b0 ++
      wordBlock 10 60 0x5314d5514e5554f46d1a4711d47d1e481214d5374d1364892349524499274a1294c92c4cd2d4bd304c52e4a92b4050040d0245d164651841d0641504435094290c4210b4390f44d1144910 ++
      wordBlock 10 60 0xa02909827094240300e0340f05c1606c180641a0741c0441004c14054120040000c020140401c060240802c0a4e1394e93b4f13d4f93f5014151145509435194851d495294b5495054d51 ++
      wordBlock 10 42 0x1284b1304d11847120490d4370d03611443108440e0390e83b100410f83f0f03d0c0310c83307c21078200ac2a0b42f0b02e08c22).toArray

theorem row5590_length : List.length beta1betaModes.m1890.bad = 522 := by decide +kernel

theorem row5590_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 0 100 = true := by decide +kernel

theorem row5590_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 100 100 = true := by decide +kernel

theorem row5590_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 200 87 = true := by decide +kernel

theorem row5590_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 287 70 = true := by decide +kernel

theorem row5590_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 357 59 = true := by decide +kernel

theorem row5590_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 416 53 = true := by decide +kernel

theorem row5590_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 469 48 = true := by decide +kernel

theorem row5590_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1890).kinds (stencil GateBits.models[3]! 5590).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad row5590_addresses 517 5 = true := by decide +kernel

theorem row5590 : Transfer.Receipt (stencil GateBits.models[3]! 1890) (stencil GateBits.models[3]! 5590)
    beta1betaModes.m1890.bad beta1betaModes.m5590.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5590_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5590_window0 row5590_window1) row5590_window2) row5590_window3) row5590_window4) row5590_window5) row5590_window6) row5590_window7)
  rw [row5590_length]
  exact h

theorem row5592 : Transfer.Receipt (stencil GateBits.models[3]! 1866) (stencil GateBits.models[3]! 5592)
    beta1betaModes.m1866.bad beta1betaModes.m5592.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row5598_addresses : Array Nat := (wordBlock 11 60 0x68ad1da4349682d097f2fd600bfd80b02608c0d82b0660ec2184b0a618c358730b61ec4189313628c458ab1662ec618db1d634c718f31963ec8190b22648c9593323652cad9532c650c9d9732f662cc19932d ++
      wordBlock 11 60 0x71ce3dc9b8d724e31bdb80702dfdbe37d6fce19c3b88704e0dc23856a6d49ab3576a8d55a634d6a2d39a7b50694d2dad35b6bcd81aeb5f6b8d61acb3e67aced9e33f680ce59d333668cdd9c33566cd0da2346 ++
      wordBlock 11 60 0x7aef61ecbda7b6f71d03a1728e55cbb96734e6dce39d73ce7dcc39974ce9dd4ba8754e89d1ba5748dddbc37a6f2d99b3b686c4d8db23616cadc9b7b706e2db1b5b696d4db5b73766eadd1b9b89714e2dc8391 ++
      wordBlock 11 60 0x80500e0240580d01e0440d81f03a0840b813032053ab758eb5d73af760ec5d9bb2768ed5db3b7770f01dd3bb778ef5df3b977ef05e13c3788f75e2bcc78cf1de43c9794f2de6bce7a8f4deabd679ef45e83d2 ++
      wordBlock 11 60 0x24e4a49592324c4a0951222584909692521c440879112244508991522c4608b9197bcf7df0be27c6f91f2be67c0f9df43e97e0fc5f53eb7d8fb5f73ef7e4fcdfb3f77e8fd5fc3f97f4ffe003fb7f8ff5ff401 ++
      wordBlock 11 60 0x2be56caf15a2b8550ab1582ba554ab9592da5a4b296f2d85a0b216e2d4580b11662d6584b19672e45c0b997127e5049d93d27c5009d13c26e4c49b1302704c89a12e2724cc9a92f23a47c8d9212384788d120 ++
      wordBlock 11 60 0x39e724e91d43a6754c3188308628c398930a62cc619631c648c699731e64cc8194322654a514b29c530a794d2a0548a895328450ca214528c520a39492f05e8ba1762f25ecba9772f85f8be97f300608c0983 ++
      wordBlock 11 60 0x34c6a0d39a9330664cd19b338678ce99f340684d11a4346694eb1d83ae764d51ac3606d8d59ad3626dcd91ae3686e0d99af36a6e4dd1bc37c700dd9bd37e704e11c4386714e81c6394730e89c7396734e71c8 ++
      wordBlock 11 60 0x3be784f11e33c8798f29e73d07a8f49eb3d87b8f81f23da7bcf89f33f47f8fd9ff3e87d8fc1fc3ea7dcfc9fd40080900a034088190621040a81d06a1141c8210920a41e82509a0b4288590aa174308690ca1b ++
      wordBlock 11 60 0x4548a114a3546c8b116a304628c919a3445c8bd1ba3847c905212434889151fa4048c92124a4749493125a4d49c9412924f4a28e51da3c47a8e90ea1f43c87111a2244288112a2744c890ed1db3b8774ef1e0 ++
      wordBlock 11 60 0x502a0149a9252ea654aa9452ca614628d522a3d4828e4bc97d31a624c09852c2594b496d2a2564ae9752e2534aa9b53626e4e49cd3a2754de9c138a774f29d93c27b4f89f53d2644cc99533a694d49ad3422b ++
      wordBlock 11 60 0x5aab656bada5b0aa153aaa552a714eaa3548a794faa0542a894da9a54ca95602c157eb09622c3562ac9562ad55cabd582ab568ad559ab956eae15b2be576af15eaba50ca0d42285504a1d44a88516a293fa7e ++
      wordBlock 11 60 0x100440b81302a0400b012028b85712e35c8b95732e75d0ba5752eb5d8bb5772ef5e0bc5792f35eabdd7a2f65f0be57dafa5f8b45692c558cb2163ac9594b2d662ce59ab4167ae05bcb6d6e2df5bab5169ad6 ++
      wordBlock 11 60 0x7e1002104407c1242384808c13c2884b09a1382804a098154298540a415c2c8560b00cc1d8320740bc1b82b05a0b81b02a0580c41c83d06a0c01c03c068004028070060000200600403c0580d0120380500c ++
      wordBlock 11 60 0x1242304709512e2504b0991362604d0730da1bc388720d81b83807f10a1e44387e1081e04307b1021e84007d1061d43b87c1041d03b01b0340740f81c03c084100250460901102904e0a01301903010421845 ++
      wordBlock 11 60 0x1b8384698d51ba37c718d71b6378710d61b43946c8e41b02ac548aa1502884f0a013828c4f8a113a29c528a614817c3085e0c018c310670ca198320690d61a03505b0b41742e08b1122284409112623447890 ++
      wordBlock 11 60 0x1e83cc7a8fa1f83d87c0fb1fa3dc7c8b61702dc5c8ba1782ec5e8ac15a2b8578b01642c4598b416a398740e71d23a8760eb1da3105f0c01843145f8c1186318640ca19831c648cb19a338680cf1a2380690d4 ++
      wordBlock 11 21 0xfe2003fc80902210410831032124148390a21842c868ef1e23b8780f2).toArray

theorem row5598_length : List.length beta1betaModes.m1872.bad = 1041 := by decide +kernel

theorem row5598_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 0 100 = true := by decide +kernel

theorem row5598_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 100 100 = true := by decide +kernel

theorem row5598_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 200 87 = true := by decide +kernel

theorem row5598_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 287 70 = true := by decide +kernel

theorem row5598_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 357 59 = true := by decide +kernel

theorem row5598_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 416 53 = true := by decide +kernel

theorem row5598_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 469 48 = true := by decide +kernel

theorem row5598_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 517 44 = true := by decide +kernel

theorem row5598_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 561 41 = true := by decide +kernel

theorem row5598_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 602 39 = true := by decide +kernel

theorem row5598_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 641 36 = true := by decide +kernel

theorem row5598_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 677 35 = true := by decide +kernel

theorem row5598_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 712 33 = true := by decide +kernel

theorem row5598_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 745 32 = true := by decide +kernel

theorem row5598_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 777 30 = true := by decide +kernel

theorem row5598_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 807 29 = true := by decide +kernel

theorem row5598_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 836 28 = true := by decide +kernel

theorem row5598_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 864 28 = true := by decide +kernel

theorem row5598_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 892 27 = true := by decide +kernel

theorem row5598_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 919 26 = true := by decide +kernel

theorem row5598_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 945 25 = true := by decide +kernel

theorem row5598_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 970 25 = true := by decide +kernel

theorem row5598_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 995 24 = true := by decide +kernel

theorem row5598_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1872).kinds (stencil GateBits.models[3]! 5598).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad row5598_addresses 1019 22 = true := by decide +kernel

theorem row5598 : Transfer.Receipt (stencil GateBits.models[3]! 1872) (stencil GateBits.models[3]! 5598)
    beta1betaModes.m1872.bad beta1betaModes.m5598.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5598_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5598_window0 row5598_window1) row5598_window2) row5598_window3) row5598_window4) row5598_window5) row5598_window6) row5598_window7) row5598_window8) row5598_window9) row5598_window10) row5598_window11) row5598_window12) row5598_window13) row5598_window14) row5598_window15) row5598_window16) row5598_window17) row5598_window18) row5598_window19) row5598_window20) row5598_window21) row5598_window22) row5598_window23)
  rw [row5598_length]
  exact h

theorem row5616 : Transfer.Receipt (stencil GateBits.models[3]! 1864) (stencil GateBits.models[3]! 5616)
    beta1betaModes.m1864.bad beta1betaModes.m5616.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 6 60 0x59751545049338f34c2ca1c62480400c2144e39ebbd35db7badbf0c72cecae9aa79a88e292579d7e181c6d865a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers201
