module

public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers7

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row340_addresses : Array Nat := (wordBlock 11 60 0x8ff2dde5bd087ab2d663308894568a4a3758f02003f67f6ffd5fb016c6a81f746c95b3e96dcb390b22e46c9261ec261cc3e87f10621443870ba175b2f66b26e504c58a714a0e44aa354966bce28af4c631cec ++
      wordBlock 11 60 0x5dab51cb2d75e544dcc42070545e8dd1ca3b47e90516a4549a93d28a534aa90d2ca654ce9a535a6d4ae1138183aeb9dc3ba776fb5b9b6d648c9e7f500a03416835089fb03246483913245723446f0aa5e3432 ++
      wordBlock 11 60 0xa091f56550c6aad4569ad698931a63cc999733260cce99af754ea9e84b09a57368964fd5fd3fe7d90a602c0a67aa91e0c2a6e51d99faa67870b5b64715beb85a34336910d9a52ac78f0dda1b778631fa0ac10 ++
      wordBlock 11 60 0x9292f1beab092d3018440f590b39ecbd55a112e2644e89f14228c477c0f8d8cc588b316a2dc5c8bb152324658cd19e344698bcc59ef3b78d4ec9db3bf5eec759d29b756f96124f37e0fc9fbc018090256d2dd ++
      wordBlock 11 60 0x9a1346694d89b336a67cdc9bd37e71ce49cb36e544e79d13a676cee9df399acca15f53da7c3b176aef9d536695ed9d50c6d960da658b006c4fae56322716b0d92c2c71aaa955cb8972f29e7cbf61d051bd2ae ++
      wordBlock 11 60 0x73ee81d0ba2746e91ee41b944be67a2fb9eabf54e3e69eebd99cba99e4a8951cfb9f91d63832068b0d21ac829112423e2e5722ba595cbb726d51ec31256305e86b1456706688b507a8cb99950f93527dadca6 ++
      wordBlock 11 60 0x55af3208c3a9272ea85392592ba98832c69aded57bd182d1024acbda16e51a934e5a4bbd89b336aedfd593da8311164bcc8a20e556aaf062acd1ac380568f6e0d44693932a893976fd309ccb9a736e71ceb9e ++
      wordBlock 11 60 0x57cbf9b029f7cf1ae554f96e0da9602dc604c8d9f36f54af0a0342b8e52d27fb8c588b8982326680dd153bc48170ba3bcb5a0ee3981d025c6d05baaa878b0be3c4b671ee41863066990ed632e7616ca1a5b79 ++
      wordBlock 11 60 0x65acc64cc9e62f46652b18a48c6a96ca76374c16cb3b84efaa01c086e2dad6f2e090321e47b426ed0c23dbc979d04e072ec5ccbc5ad44983ed722b4216bb181af46270ee217a31c66ea69d2be48473c1c4b8a ++
      wordBlock 11 60 0x7a4b464c49d59ef7dc1cd4709359f13859c2e1a75af85f8ebdd9bbc74efbdf8cbe614f5de9aee986c455ac489a6bce6ebe15751555e461760ed1deaf5670ea278b1e64300a03c748dec7d82d098f4ca9a9b4f ++
      wordBlock 11 60 0x91504a06b29878df19b44d83cada8c2b7a46aee97c5f75aee639c6e58340d9e48090d23a3cb47693439ab2d8a3d2915c4d5573382972bd9d4d7e54ba67e8fe5feaff6c2fa655ac258af21e6b0d60eb1d66bd6 ++
      wordBlock 11 60 0x12a0bcb126a130590480ad288570228bc3903dc261cd45c0d89112307e388f90c6304644cd19c3062352b21042485cff2624d89b92c8830f43746a16f2e82ec5a9ea3e090d25b646cafcdfc3fc7d10a1b7484 ++
      wordBlock 11 60 0x2ae74c768283b0824779da1e47702a8ea2b2754321330d021c9b10106a6bc1c1272502305493a2ac049280174aa228541392aa080129172304648d11e23e4582b88f1dc0a4ad9d9414961072164040a84895d ++
      wordBlock 11 60 0xce88d122284548ad17a2235851cdaa314648d91ba394788c0dc1be38a8650d21e43e880d4221430024069032084208490a216408380cb1cc06c9f98f3a47d0ca99930e0700f9f80a83a4ac1d40487f4298e7 ++
      wordBlock 11 60 0x39c0440b10d21c43c8811122a4306501a27c6346694019c504370c72767413089415e34c171462c267934a724ba0ac4e14f140378a88f92404841b83c5185f0c008931c650cc18623a8203e0802e05d47f863 ++
      wordBlock 11 60 0x3466913d1a733e450fb9fc1a281d06a154029a02204916e2f87b1eb3e289d161e046a8ed40281504a0d4428a4fea3947a90522a554ba8d47c9d13aa1d4ec9dd3da7c4e6020bd80c2fe1ac6293839e1a461937 ++
      wordBlock 11 60 0x278620c9196308074110eb04c75901a0b4267fd2f09205857d31a6f4b441d27a541c8631302674e29704d09f1ac361220fc4986a8d59ad3606c4da1a94fc59944a87528a64dd1bb37e700e09c4372680d09a2 ++
      wordBlock 11 60 0x1626cc931b71645a094a960ba4a8de8b43862c0d30c42f45f8520a620c29cc599332e614660cf3ec7ec558d040c2e87f0b617a7a4f787644c1dd1a23a2566f11e8792944b05992d0ea8700300a01e05064018 ++
      wordBlock 11 60 0x29c5b0e39e54803d024065108288608e00084d0a99773967b1238fd0c27a0f71de3be788f183d5080f94328b080a4c18a792f25f42688809e22d272530a244cc50524be9993825b12c25c3d87f2dc5cc430fb ++
      wordBlock 11 60 0x3f41c83991c40a8310a2001e03c5320dc1aa35c7aa424948e13e85a3c24903c1250b6a142e2925304b82ca7802005409a510da448c819b0e276cee8741262b86902d28a580cea6508617c3f09b17236800930 ++
      wordBlock 11 60 0x27a624e89f341e844af1630b01082f07d1322e06c80025e534b59c63c88fc798460c02044f0bf1b6008989502e2724f32451f012d20a490726c8d703a36c594b39692d4104e103234a1a926a520d838c741f5 ++
      wordBlock 11 60 0x3ae8112ba6b4da5b4b90470c4208508c01be00c991522ec728f3a461f4128330851463087080526a550bc1cc3da9208009d06689516834452520a483b46652ca603043601c0584e20a038c08500de32472819 ++
      wordBlock 11 15 0x294a1143154078118213f22b08d85611c3b01395a).toArray

theorem row340_length : List.length (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) = 1335 := by decide +kernel

theorem row340_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 0 100 = true := by decide +kernel

theorem row340_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 100 100 = true := by decide +kernel

theorem row340_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 200 87 = true := by decide +kernel

theorem row340_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 287 70 = true := by decide +kernel

theorem row340_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 357 59 = true := by decide +kernel

theorem row340_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 416 53 = true := by decide +kernel

theorem row340_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 469 48 = true := by decide +kernel

theorem row340_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 517 44 = true := by decide +kernel

theorem row340_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 561 41 = true := by decide +kernel

theorem row340_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 602 39 = true := by decide +kernel

theorem row340_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 641 36 = true := by decide +kernel

theorem row340_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 677 35 = true := by decide +kernel

theorem row340_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 712 33 = true := by decide +kernel

theorem row340_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 745 32 = true := by decide +kernel

theorem row340_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 777 30 = true := by decide +kernel

theorem row340_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 807 29 = true := by decide +kernel

theorem row340_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 836 28 = true := by decide +kernel

theorem row340_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 864 28 = true := by decide +kernel

theorem row340_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 892 27 = true := by decide +kernel

theorem row340_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 919 26 = true := by decide +kernel

theorem row340_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 945 25 = true := by decide +kernel

theorem row340_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 970 25 = true := by decide +kernel

theorem row340_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 995 24 = true := by decide +kernel

theorem row340_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1019 23 = true := by decide +kernel

theorem row340_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1042 23 = true := by decide +kernel

theorem row340_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1065 22 = true := by decide +kernel

theorem row340_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1087 22 = true := by decide +kernel

theorem row340_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1109 22 = true := by decide +kernel

theorem row340_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1131 21 = true := by decide +kernel

theorem row340_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1152 21 = true := by decide +kernel

theorem row340_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1173 20 = true := by decide +kernel

theorem row340_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1193 20 = true := by decide +kernel

theorem row340_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1213 20 = true := by decide +kernel

theorem row340_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1233 19 = true := by decide +kernel

theorem row340_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1252 19 = true := by decide +kernel

theorem row340_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1271 19 = true := by decide +kernel

theorem row340_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1290 19 = true := by decide +kernel

theorem row340_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1309 18 = true := by decide +kernel

theorem row340_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1111).kinds (stencil GateBits.models[3]! 340).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad row340_addresses 1327 8 = true := by decide +kernel

theorem row340 : Transfer.Receipt (stencil GateBits.models[10]! 1111) (stencil GateBits.models[3]! 340)
    (alpha1betaModes.m1111.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1111).kinds)) beta1betaModes.m340.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩,row340_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row340_window0 row340_window1) row340_window2) row340_window3) row340_window4) row340_window5) row340_window6) row340_window7) row340_window8) row340_window9) row340_window10) row340_window11) row340_window12) row340_window13) row340_window14) row340_window15) row340_window16) row340_window17) row340_window18) row340_window19) row340_window20) row340_window21) row340_window22) row340_window23) row340_window24) row340_window25) row340_window26) row340_window27) row340_window28) row340_window29) row340_window30) row340_window31) row340_window32) row340_window33) row340_window34) row340_window35) row340_window36) row340_window37) row340_window38)
  rw [row340_length]
  exact h

def row344_addresses : Array Nat := (wordBlock 8 60 0x68864e5d667853567180797a93776e58619850959697945a887589545f638a87826d575c8b7d7e7f59656c8e7c6f556a607b6b745e69728c5b677670 ++
      wordBlock 8 60 0x4a441310142649081f28353615190b3e3734121730070d3a3b4d3d390f18381d1a111c21332f31323f2e0905038f90918d6273924f64838485815152 ++
      wordBlock 8 33 0x16001b240129414c4243401e253c0a230c204502040e22062b272c2d4b2a464748).toArray

theorem row344_length : List.length (alpha1betaModes.m1061.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1061).kinds)) = 153 := by decide +kernel

theorem row344_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1061).kinds (stencil GateBits.models[3]! 344).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1061.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1061).kinds)) beta1betaModes.m344.bad row344_addresses 0 100 = true := by decide +kernel

theorem row344_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1061).kinds (stencil GateBits.models[3]! 344).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1061.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1061).kinds)) beta1betaModes.m344.bad row344_addresses 100 53 = true := by decide +kernel

theorem row344 : Transfer.Receipt (stencil GateBits.models[10]! 1061) (stencil GateBits.models[3]! 344)
    (alpha1betaModes.m1061.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1061).kinds)) beta1betaModes.m344.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row344_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row344_window0 row344_window1)
  rw [row344_length]
  exact h

end Seven.GateSheet.beta1betaTransfers7
