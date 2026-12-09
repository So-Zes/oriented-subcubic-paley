module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers48

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1064_addresses : Array Nat := (wordBlock 10 60 0xdd777de381deb74ddb7bdff70dc773dcb7cdf76fdfb80d974bd6b5ed7f62da36ddbb51d4b54d4f69d1758d675cd7766d9f6cd334dd3f4ed5f5bd8763d936adaf46d1f49d2360d5756d2b50 ++
      wordBlock 10 60 0xee3adee7bdeb3b2ed3b5edbb7eebbbef3abebbb1ecfb0e9795e5b98e6f9ce93a7e9ba9ea397e7b9de7fa0eaba3e8ba1e6b99e4f83e1791e2f8ce0b8de3b92e5386e1f89e238ae138fe4379 ++
      wordBlock 10 60 0x59167561595555d57d6354d565796156d6558bd5f5bd4f67def87e2f8fd7f63daf6fdcf77e5f9be7fa3dff93e9f83ceefbbff13d0f47d3f4bc2f17cbf2bccf37c6f1fcff0fc1f23c9f03af ++
      wordBlock 10 60 0x6c5b264995665986098361987621896298b64d94669846318d6398f66d9664197645855d9785f9685b16d5b96f601705e57a5f17d5fd815a96b5c9735d5745ed775c569551575716656960 ++
      wordBlock 10 60 0x775de745d4749d574dd8769d975ddf781ba701c9729cc6d5b66e1b96edc3709c4715c671dcb6cdb76f5bc6f9bf721c16d1a1695a36c1a26adac6b9af6719d67d9e69da66a5a8691a06b5aa ++
      wordBlock 10 60 0x86a138863286e208220783a0282a0f7f1fb7f6098320d81601801ff80e0682e047f9ec7a1ee7a9e4795e679deb7bdf37d1f57d9ed7ddf87a5f17e5fa7c1f2785e278dcd739cf741d676ddc ++
      wordBlock 10 60 0x8b22d8ea4792254856229264a892258be3c93e4e9425195a378e21085e1d92e1e88e16862309164694e1487e31956348ce368d63b936268e6529322e89e288a62b8aa3d8fa408fe1184a19 ++
      wordBlock 10 60 0x97a6b9b281a0282a0e70a1684a1a87a3e9498688a2690a4696972629d25d9d67695e5f99a8e9b6779ea799f27ba2e8aa368c9625999e689c6789ba639926596a73a76699ca42906439121c ++
      wordBlock 10 60 0xb06c5b1ac7b22e1b8ac2b8eebb72ddaaea9a96afaf29ea9ab1ad2b3ad6b6aa2b7ae29fa82acaaaaeaeea2a8ea7a86bdaeab2a92b9ab6b09f697a629aa66609aa7e9fe93a6e5b9be95a7292 ++
      wordBlock 10 60 0xc82dabe6eab5aecbb6efbbb04b46e8ba6f4bd6beb4adbb3ed4c0b03b0ec9b2ad0b56e4b96e6b32f0bc6f2bced8bdaf7beafbbf2fdb12cdb4ebfb3adfb5ed9b7ae0b2ee7be2febff00c06c0 ++
      wordBlock 10 60 0xcc331d0b32c9726cd335cab37cf33fca329d0f27ce340d133ad072bcf73ecb73bccf36ce70dc4f0bc7f07c4315c8722c9323c5b17c671cc6f05c1b1ec2b0cc3f08c5312c470ec631ac271d ++
      wordBlock 10 60 0xe43a0ec2c0f43e0c0310c8331084d0844f094510a43f12452130431142f064030680c0401b0000e03c090441405c010100a048130180d0601e0080501c0802c150581f0801c0772ccbb2f ++
      wordBlock 10 60 0x1fc561d0761706c2286e194681dc8015c7817861180591c8671c0751e862168711b46f1ec661a4480f04b104341104e0882609c2d0b84a14c550ac240d4361004611c5008c280a8540dc38 ++
      wordBlock 10 60 0x2e48c22c8e2348f288b02c4912e89e274a92b8a3298aa264af284b32c8b52d093248952509b270a4294ad2409f29cac2088120c842145d1a86b1e48621c5816c5f2208918c641cc7d1f07e ++
      wordBlock 10 60 0x33cea300c72f8d3384e038ce4388d535cd6364d8398bc314da36ce83a4bd310c6340c8374de328d13bce5370eb37ced2fcc932cd230cc13c0cc39cec3b8b625897280a82dcb82ec98268ab ++
      wordBlock 10 60 0x539515055249d4b5311e3fd0e43d1244d1f3c4f23d0f33d510450f741d083e0f94010945d0240511459184651a419153e8fb3f0fd3f9034110a42d0c4351b47105475203d921308cd350ce ++
      wordBlock 10 42 0x525234912548926509454a1294c93c51d2a4cd344ed435292b4d5364f53e511315192c4b52e4bd304dd384e53a4fd4053d505214d).toArray

theorem row1064_length : List.length beta1betaModes.m3222.bad = 1002 := by decide +kernel

theorem row1064_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 0 100 = true := by decide +kernel

theorem row1064_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 100 100 = true := by decide +kernel

theorem row1064_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 200 87 = true := by decide +kernel

theorem row1064_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 287 70 = true := by decide +kernel

theorem row1064_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 357 59 = true := by decide +kernel

theorem row1064_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 416 53 = true := by decide +kernel

theorem row1064_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 469 48 = true := by decide +kernel

theorem row1064_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 517 44 = true := by decide +kernel

theorem row1064_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 561 41 = true := by decide +kernel

theorem row1064_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 602 39 = true := by decide +kernel

theorem row1064_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 641 36 = true := by decide +kernel

theorem row1064_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 677 35 = true := by decide +kernel

theorem row1064_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 712 33 = true := by decide +kernel

theorem row1064_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 745 32 = true := by decide +kernel

theorem row1064_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 777 30 = true := by decide +kernel

theorem row1064_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 807 29 = true := by decide +kernel

theorem row1064_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 836 28 = true := by decide +kernel

theorem row1064_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 864 28 = true := by decide +kernel

theorem row1064_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 892 27 = true := by decide +kernel

theorem row1064_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 919 26 = true := by decide +kernel

theorem row1064_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 945 25 = true := by decide +kernel

theorem row1064_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 970 25 = true := by decide +kernel

theorem row1064_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3222).kinds (stencil GateBits.models[3]! 1064).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad row1064_addresses 995 7 = true := by decide +kernel

theorem row1064 : Transfer.Receipt (stencil GateBits.models[3]! 3222) (stencil GateBits.models[3]! 1064)
    beta1betaModes.m3222.bad beta1betaModes.m1064.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row1064_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1064_window0 row1064_window1) row1064_window2) row1064_window3) row1064_window4) row1064_window5) row1064_window6) row1064_window7) row1064_window8) row1064_window9) row1064_window10) row1064_window11) row1064_window12) row1064_window13) row1064_window14) row1064_window15) row1064_window16) row1064_window17) row1064_window18) row1064_window19) row1064_window20) row1064_window21) row1064_window22)
  rw [row1064_length]
  exact h

end Seven.GateSheet.beta1betaTransfers48
