module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers182

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5196_addresses : Array Nat := (wordBlock 11 60 0x89513225c4d89d13e284518a515229c558710e61d43b8790f62e45d8bd17e304618c518e324658cd19e344698d51ae3646d8dd1be384718e91d6394738ed1de3c4798f91f63d47b8fd1fe2b4578b11662d45b ++
      wordBlock 11 60 0x98f32242c8490d22243c8b91922a44c8e91b20241c829032664c49b9352724fc9e93b282514a3949286534a794b2a6544ad9592aa55c9392324a4a49692b25e4848f87d0fe2044188510e2244688b11e24449 ++
      wordBlock 11 60 0x9dd3be794f39e13c6724e59cd39e744ea9d33ae764ed9692d65b4b79712e65d4bb9792ba57cb09672c6594cc99b32e674cf9a13466acd39a53526c4d79ad36e6ccda9812fe60cc298930e62cbd97d31a64cca ++
      wordBlock 11 60 0xa654ce9a536a6b4de80501a053d27acf69ef3e27ccfa9f73f27fcfd9fd46a8dd19a3d4728ed21a3f48281d04a0d41683d08a1542685d0ca1b43a88d12a1f44289d14a3145a8ad179c138a70ce39b93766f4df ++
      wordBlock 11 60 0x38a718e49cb39a740e39ce390728e61cf342688d19a434a69a9d53ba794fa9ed3fa81506a1543a89516a3547a9152ea6549a95536a754faa154693d29a4d4a291523a494969c539a554ae9652da614c69752f ++
      wordBlock 11 60 0x312628c598c31c634c819132463cc999432c654cc19933465cce19d33c66cd019f306610c298630e620d41a73546a4d59ac35e6c4da1b635a6c8d71b03666d4dc1b73726e8de1bf382710de9c23766f8e01c3 ++
      wordBlock 11 60 0x3a474cea9d43ac75cec1d93b476cee20440a81903a0841283d0720a41882d06a124268450821442a8590ba184328690e21b43a8790fa204427ccfa1f63ea7c4f91f73f67e8fc1f93f87f4ff1ff40480d00201 ++
      wordBlock 11 60 0x4d29a935a6c4da9b937a704e29c922a4448c91d212434989352724b4949252424f4a094529a524a895d2c2564aa9652d25e4b69712e9dd3bc784f01df3c478cf29e43cc79cf41e93d67a8f61ed3e07bcf71d1 ++
      wordBlock 11 60 0x532a6d4ea9f538a79502a150ea214528951ca354628b520a3d182314648cd1a2354708dd1b2394748f51e23b47c8fd2024144488d1222644a89d142294548ad1622d45e8b92fa604c699132a674cc9a131261 ++
      wordBlock 11 60 0x586b39652cb590b2566acc59eb4168ad25a6b516b2d55aeb616cada5b6b716eadf5bcb8170ae25c6b9172a804fea054128350ca15422744ec9cd3aa774f09f13da794f49f53f292522a554b297526a514c29a ++
      wordBlock 11 60 0x626c558a31662ec618cb1a636c715d2bb578af55f2bf580b05512a3548a9952aa7550aa5552ab558ab5572af560acd58ab2568ad55c2b956cadd732e75d0ba5752eb5d8bb5772ef5e2bc1792c5588b1963ac2 ++
      wordBlock 11 60 0x674ced9e33d67ccfda0341684d0da234568ed19a4349696d29a634d69cd3da830560cbd17b2f35eabdd7c2f95f4bf17dafd5fcbfd80301604c1181b1d63cc7d9032160ec2184b0a616c318731061ac3d89311 ++
      wordBlock 11 60 0x6d4dcdb93756e8dddbb3796f0dc5b835a6b6d71af35d6bed8db13656c8d9db33696d0d81b0b556a8d5dab3596b0d45a9353644c9191b2564ec9994329654cad9632d65ccbd98331664ccd9a33566ccdd9c339 ++
      wordBlock 11 60 0x70ce25c5b88714e35c637b6f4df5be37f6fce05c0383704ea5d43aa756eb5d63af75cec5d83b3764e3dc7391720e4dc939472ce55cbb99730e6dce39d734e7dcf3a5746e91d13a774ce85d036c6dcdb5b7b6b ++
      wordBlock 11 60 0x7a6f51eabf67eefe1fcbfa7f6ff1febd87b2f69edbdc7baf7df0bde7c0f95f13e37c8f99f3be87d2fa9f5bec7dafd1fabee7defcdf93f07e2ed5da3b6770edddcbbe77ef05e03c2786ee9ddbbd778e15c2387 ++
      wordBlock 11 60 0x81b03a07c1082304a09c1482b05a0bc188350660dc1c83b07a0fc2084308a11c2484b09a13c288530aa15c2c85b0ba17c308630d6194348670da1bbd67aef11e2bc678ef21e4bca798f2de6bce79ef41e8bd2 ++
      wordBlock 11 60 0xa014c29000002008018050080180380901002c0501f0400840f023048094110270500a41300e01e030068120260400881402a0580b8180320680d81c03aff9ffc0080300a01c0480b01a03c0881502605c0c ++
      wordBlock 11 60 0x740f41e03f07c104200430841102284708c0ac150310660c01902d05e0b0170350681542a0570ac1642c0630ca1883205a0b816c2e85f0bc180308670cc1a43406a0d61b4360490901302684b09413c2884e ++
      wordBlock 11 60 0x11022c4506f0dc1d43b8740ec1c4398700e41e43c07b0f426c4d09d13827c4f0a114028c510a51482bc588ae160298540a71522b0568ab1542344609112023c470931242544b89412c2644c03706c0e41c03b ++
      wordBlock 11 60 0x1762e85f8be17a2f0628c418430c600c116a2d0598b216e2d85c0b91b43646d8dc1bc374700df18c328648c818e32c660cd19e338680d21a83606b0d11a635c6a87d0f81f83f88110020c4108510821c43089 ++
      wordBlock 11 60 0x1c2388738e91d03a8720e61c6394758ec1de3c0770ed1e23c8798f41ea3d88991423a47c8f12022a45c8b1182364708d119242488921231fe400821032044048290621041c8490a2164308690f21c44088912 ++
      wordBlock 11 60 0x3025f0bf1803044dc9c13526c4989292824e4a89492b2584b49713025e4c499133268548a99392764e89e13d27c4fca014128450ca2944298528a715029a52ca795128c520a39491ee3e07d0f91f63f07e8fe ++
      wordBlock 11 42 0xaa1552ac55cac1592b456cae15d2bc57cb01612c458cb21652cc59cb41692d45acb616d2dc5bcb81712e45ccba1752ec5dcbc9782f45ecbe97f).toArray

theorem row5196_length : List.length beta1betaModes.m2604.bad = 1362 := by decide +kernel

theorem row5196_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 0 100 = true := by decide +kernel

theorem row5196_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 100 100 = true := by decide +kernel

theorem row5196_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 200 87 = true := by decide +kernel

theorem row5196_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 287 70 = true := by decide +kernel

theorem row5196_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 357 59 = true := by decide +kernel

theorem row5196_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 416 53 = true := by decide +kernel

theorem row5196_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 469 48 = true := by decide +kernel

theorem row5196_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 517 44 = true := by decide +kernel

theorem row5196_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 561 41 = true := by decide +kernel

theorem row5196_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 602 39 = true := by decide +kernel

theorem row5196_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 641 36 = true := by decide +kernel

theorem row5196_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 677 35 = true := by decide +kernel

theorem row5196_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 712 33 = true := by decide +kernel

theorem row5196_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 745 32 = true := by decide +kernel

theorem row5196_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 777 30 = true := by decide +kernel

theorem row5196_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 807 29 = true := by decide +kernel

theorem row5196_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 836 28 = true := by decide +kernel

theorem row5196_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 864 28 = true := by decide +kernel

theorem row5196_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 892 27 = true := by decide +kernel

theorem row5196_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 919 26 = true := by decide +kernel

theorem row5196_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 945 25 = true := by decide +kernel

theorem row5196_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 970 25 = true := by decide +kernel

theorem row5196_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 995 24 = true := by decide +kernel

theorem row5196_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1019 23 = true := by decide +kernel

theorem row5196_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1042 23 = true := by decide +kernel

theorem row5196_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1065 22 = true := by decide +kernel

theorem row5196_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1087 22 = true := by decide +kernel

theorem row5196_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1109 22 = true := by decide +kernel

theorem row5196_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1131 21 = true := by decide +kernel

theorem row5196_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1152 21 = true := by decide +kernel

theorem row5196_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1173 20 = true := by decide +kernel

theorem row5196_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1193 20 = true := by decide +kernel

theorem row5196_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1213 20 = true := by decide +kernel

theorem row5196_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1233 19 = true := by decide +kernel

theorem row5196_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1252 19 = true := by decide +kernel

theorem row5196_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1271 19 = true := by decide +kernel

theorem row5196_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1290 19 = true := by decide +kernel

theorem row5196_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1309 18 = true := by decide +kernel

theorem row5196_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1327 18 = true := by decide +kernel

theorem row5196_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2604).kinds (stencil GateBits.models[3]! 5196).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad row5196_addresses 1345 17 = true := by decide +kernel

theorem row5196 : Transfer.Receipt (stencil GateBits.models[3]! 2604) (stencil GateBits.models[3]! 5196)
    beta1betaModes.m2604.bad beta1betaModes.m5196.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩,row5196_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5196_window0 row5196_window1) row5196_window2) row5196_window3) row5196_window4) row5196_window5) row5196_window6) row5196_window7) row5196_window8) row5196_window9) row5196_window10) row5196_window11) row5196_window12) row5196_window13) row5196_window14) row5196_window15) row5196_window16) row5196_window17) row5196_window18) row5196_window19) row5196_window20) row5196_window21) row5196_window22) row5196_window23) row5196_window24) row5196_window25) row5196_window26) row5196_window27) row5196_window28) row5196_window29) row5196_window30) row5196_window31) row5196_window32) row5196_window33) row5196_window34) row5196_window35) row5196_window36) row5196_window37) row5196_window38) row5196_window39)
  rw [row5196_length]
  exact h

end Seven.GateSheet.beta1betaTransfers182
