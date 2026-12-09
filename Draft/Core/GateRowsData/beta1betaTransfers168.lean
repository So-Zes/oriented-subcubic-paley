module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers168

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5108_addresses : Array Nat := (wordBlock 11 60 0x7c4f79eeb6f6e0f71ed81602af69ecb716e4050099232480480881001e0389592c16a2d80680c2a0545a5349016028750eb7b0f5c38071012020598b42e65d0038066dadb99a3332a65480280400600800800 ++
      wordBlock 11 60 0x75ceb5f1be46c2d89d53a90560a9d43a70520a1b1b6415e2c01382604a09011927250088108720e63a4743a674ae29c582003e5d8ba92524c0780e81c0360680cb736e82dc5c01802edd5bb3a4746f85f03df ++
      wordBlock 11 60 0x861b8378420821001fb6c6d6fb1f583e07aed1d9bb676aee1dbbea7d2fa1f3bb2762ec1d7be67ca0f01d83a0721b03683806e0d81a8340660c83a0750620c1b2b666ceda9b4b681622c81782e05a0b1d63ab ++
      wordBlock 11 60 0xee578afb4b698570ae8b917420841bc478620040b1a6324b49715a2b6ef1ddb1862eee9dc9582b2cd99a87e0fe554aa31662a1f03e92f2602ec5e1562ae5acb63536a45a4b507a0f659cb41652cc4a495044 ++
      wordBlock 11 60 0x63e31c640c518ce69cc93226230c6208610e4d09993526cc798e948292e61cb94a2963046114628e510a28790f0588b1b4d69ed39c738f2c0585a8351638c6c768ec2c811822b8c71aef9debc2782f01df876 ++
      wordBlock 11 60 0x20e41882b3c67621042b7f700508a1b24646df5bf140282d55aa0c017e4ec9e392728e4d9d33927c4fdcb395644c849e96e2da12023b776f0de9bcb7c6f62f45f139274e45c833866e4dc9c0c91943bc77320 ++
      wordBlock 11 60 0x64e4748f33e67a3746f0db1b83646d11b23835c6c0fe1fae09c0904206404800ff204c99928f61ee3e87c8f81e83d5ab0fc1f633065bc878ef19e28f01e23cc7910e21ae11c19122224408790a21243085908 ++
      wordBlock 11 60 0x1acf49e8b2e65af41e78d31a8e15c30cf1a0228458d11a4d0da13411cc39c8a9166b2d68720e5688d159632b1c6534a604a092d5dac3ce79af31e5bca7923847111322837c7033f680ca99491f2405bcb8328 ++
      wordBlock 11 60 0x118d7db035d6bc23c4714f15c2b4560ab73ae78550a914c294540a7142290518a214027dcdb9c13c2759832f12c25c4d0991302544a34613826ca7093124e1dc4091120d6dae0881124648d117230334670d5 ++
      wordBlock 11 60 0x622fb9f6b14626b45692584b2130259720d61a8348680ce198328647aaf59993310ba1843005f0bc1702db890c618891121744e85d039f0b41642c0570ac155e9bd40a41442a0532e21402784e09ad21a388d ++
      wordBlock 11 60 0x5bcb86314615bab716dcd59a8b8d714bb978b696c97d5aeb596aad88550a4be29051f0a21397b2f518245c5f5a8b4cbcc8a3b8bd25fcbe9b736a5ecd99b117a2e9785e6bc8bba564aefc9f8acf5a0fc1f7b12 ++
      wordBlock 11 60 0x92731262ab2562ac157aae30b0be172a9550a9952aa454f0b61618492324270a1354723a47cc398460e15aa254260977aee30322576aec9af35978af05d6ba974ae83005fe442e75cd21e432e55c85f9702df ++
      wordBlock 11 60 0x4e0bd97ac6d8dd0c61819031eafd6018e31b1a6352bd57c778eec658cc63231c64316a6d4e18a919236702a053ea794ea9a532a614b98998337e6018830f3794b2959bb3714a29330ca4948aab554ab556492 ++
      wordBlock 11 60 0x8ef1e23cc7a50ea195aab692d25d42a84506a09ffbfe8e71d24a4954fe9f9febfc7f6fe93ea7c566ad13da7a4f29e23ac768670c93aa745f0bde37c708e31c93ba767f2fe1fbbf67eb1ae362734e4fd1f9a71 ++
      wordBlock 11 60 0x4dc9b53626b4d4aed5e2694d099d332fe5fa8510aab957538e712b7570995321943270de1b2fc5f69692dc984c698a01c0298f31a00c004c29812ea5c3246450b2174be97a1ac348f71f0f01df502a017d2f9 ++
      wordBlock 11 60 0x3353211c2399cf3991b2374688d51923387b0f1172314608bd1622d4573967222945520240a2745089111a2644a6661d99899b0ea3fc7e32f331112889d73aa3ece99d0885101968730e0cab005ff19e3426f ++
      wordBlock 11 60 0x3ea7d981b04813022674cf3e47c4f71ed3de7c221c4280f01a02c043e67d1813018811064fca03466898730d3426821fc3e618c2ccf99e9968790fcca9928710e99d3388610cc9b9392664d19b43486d1da3a ++
      wordBlock 11 60 0x4128f11ec4f89d03e0744d89912e2520741091923a0540c80501203408c1982c543fe80251ca4488915612c181b03276cec817028fe9fe88f11a22c449a1344fd1f93f67f224449943288fc1f748490d44a8a ++
      wordBlock 11 60 0x82d054da1b58ad154d59aa4a0944d49a89632c92724f3c2788f61eb480905853093d47a641c82610c1cd39a63c6790f39e83cc794d29a48a31410820f93b2790720d47c8fe29c5282904e0941182083105a0a ++
      wordBlock 11 60 0x94f2a0e11c358eb2145a8c4a895669cd24a494ce01c135a6b22d45937c6fd62ac696f2e0de1bd9732ea0fc1e83b0720d9b8372b0d624b39686e8ddc1a8332d65b4268b115d66ace36c6dd8830f83105e42c84 ++
      wordBlock 11 60 0x51aa3965acc3b476e584af3b0764ea1d53ac75d2624d8b916e56cae3a474d09211594b24e81d149692a55cac9552a6784f1398734e71cf84b090e21c538c71e52ca69dd3bce51cb84708a10c2039072524249 ++
      wordBlock 11 6 0xd91b335e6b8d81b1).toArray

theorem row5108_length : List.length alpha1betaModes.m1827.bad = 1266 := by decide +kernel

theorem row5108_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 0 100 = true := by decide +kernel

theorem row5108_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 100 100 = true := by decide +kernel

theorem row5108_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 200 87 = true := by decide +kernel

theorem row5108_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 287 70 = true := by decide +kernel

theorem row5108_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 357 59 = true := by decide +kernel

theorem row5108_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 416 53 = true := by decide +kernel

theorem row5108_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 469 48 = true := by decide +kernel

theorem row5108_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 517 44 = true := by decide +kernel

theorem row5108_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 561 41 = true := by decide +kernel

theorem row5108_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 602 39 = true := by decide +kernel

theorem row5108_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 641 36 = true := by decide +kernel

theorem row5108_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 677 35 = true := by decide +kernel

theorem row5108_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 712 33 = true := by decide +kernel

theorem row5108_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 745 32 = true := by decide +kernel

theorem row5108_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 777 30 = true := by decide +kernel

theorem row5108_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 807 29 = true := by decide +kernel

theorem row5108_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 836 28 = true := by decide +kernel

theorem row5108_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 864 28 = true := by decide +kernel

theorem row5108_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 892 27 = true := by decide +kernel

theorem row5108_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 919 26 = true := by decide +kernel

theorem row5108_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 945 25 = true := by decide +kernel

theorem row5108_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 970 25 = true := by decide +kernel

theorem row5108_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 995 24 = true := by decide +kernel

theorem row5108_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1019 23 = true := by decide +kernel

theorem row5108_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1042 23 = true := by decide +kernel

theorem row5108_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1065 22 = true := by decide +kernel

theorem row5108_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1087 22 = true := by decide +kernel

theorem row5108_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1109 22 = true := by decide +kernel

theorem row5108_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1131 21 = true := by decide +kernel

theorem row5108_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1152 21 = true := by decide +kernel

theorem row5108_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1173 20 = true := by decide +kernel

theorem row5108_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1193 20 = true := by decide +kernel

theorem row5108_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1213 20 = true := by decide +kernel

theorem row5108_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1233 19 = true := by decide +kernel

theorem row5108_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1827).kinds (stencil GateBits.models[3]! 5108).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad row5108_addresses 1252 14 = true := by decide +kernel

theorem row5108 : Transfer.Receipt (stencil GateBits.models[1]! 1827) (stencil GateBits.models[3]! 5108)
    alpha1betaModes.m1827.bad beta1betaModes.m5108.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row5108_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5108_window0 row5108_window1) row5108_window2) row5108_window3) row5108_window4) row5108_window5) row5108_window6) row5108_window7) row5108_window8) row5108_window9) row5108_window10) row5108_window11) row5108_window12) row5108_window13) row5108_window14) row5108_window15) row5108_window16) row5108_window17) row5108_window18) row5108_window19) row5108_window20) row5108_window21) row5108_window22) row5108_window23) row5108_window24) row5108_window25) row5108_window26) row5108_window27) row5108_window28) row5108_window29) row5108_window30) row5108_window31) row5108_window32) row5108_window33) row5108_window34)
  rw [row5108_length]
  exact h

end Seven.GateSheet.beta1betaTransfers168
