module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows6

def input0 : Chunk := ⟨50,
      wordBlock 18 60 0xae9018d51133a98d6b32ac19180656c199206d7022f609bc429180ae8444cd852a21cd5883d622f488d8226f190bda44a8a52a296d6a64629cd2a7356a0f6b02aec0f5b03dac4a8b1326c4cd11d2e10a8902a24acda63529cae056b018d608bd4454b888d64a88932a2a0f108d821cd48a8664a8ba7352a0f50665023a1116aa22f18a8769cd6 ++
      wordBlock 18 4 0xac62a81db30a4291b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m3004.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨51,
      wordBlock 18 60 0xaa06e20f489bda40f208bd829180b69445a9116b4474a85b5a1b5c880d622f489bc62b618b69642f692b269d15a80d6a11ba89c2a918b06aec4c9b30a82ba5883c240f0918ce98d4ab19815ac0635823a510bc845ab908ca423390bcaac60b01c818d008bc042f0113221cd488bc2911ea8474195c08d8445aa88bc62a1da735aa118b01c2c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m3004.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨52,
      wordBlock 18 60 0xb09cec42bb32a2cdab056b419180664819930a4602da5116b44b4b852a21a1b86d72203588d822b618b69640ab912a2902ea446e94a8a70b29d15a80d6a076aa462ac64b01dac4a8b30aacdaa0ae94474b842a22361918ce9c2eab19ac42ab16aac6730657823a50a56445ab8687a1ca8888d6423292a224ca8932ac2360868724a8ba847445aa ++
      wordBlock 18 13 0x1b1aaa06c2b18a60782b198457a2364b30b6981c056ac2919aa466c032⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m3004.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨53,
      wordBlock 18 57 0x2a81b86d6c4aca842b21b5e903c819920ae842da5116a445ad86d721cd288bd24b4ba734aa270ab192ada5b09c2c4a8b1bc82ba511d2e10a888e862ba5902a29c2eb19cc15ac0657823a50a56442f28687a1ca8908ce42f292a224c2b932a2ac60056a01990116a21caca7352a075ab196c0730665023a1116aa22f1a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m3004.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨54,
      wordBlock 18 59 0x2cc290ae8e10ac883c698d6a99c022f61132445ad842ba1cd5883d626f190bda4ac9a446e94a8a5b5a9d12a76b2a11ba89c2ac64ab696c033b01d6c0f6b09c2c4a8b1336cc2a0ae9610a892b369cae056b018d608bd445ab872a222f5908ce4a88930aeac600664023a0116a21caca83d6ac650665022f1116aa1cae88bc62a1da735aa070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m3004.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨55,
      wordBlock 18 60 0xac62cc2912b244acd0635694ae0656c23640a46044c9113361b5c872b6203588bda42f692b264b4b932b69716a70b29cd2a73569d12a9bc6a918ab192c4cd11d2e20f0903c24a8dab19ac67306358195e08bd4454b888d622f5908ce4aca930aeac600634022f0113221a1c88bc22a19a83d6c0730657022f11132a1cae88bc69cd6a83c2c070 ++
      wordBlock 18 1 0x1b1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m3004.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨98,
      wordBlock 18 60 0xab18ec1aab09cec4cec52bb1b5ec83c7291dd08cb4233d09cf468d6457991ab646b599926664da0766a865aa636a991ada5702b5ca89736aa902ea446e96d6a70b29d12a7456a076a9bc6ac64b03d6c1abb1326c4cdc6d7320f5c857b2364c8d9b2631d02b7468e66071995c6ac75c5aab16ab1713c657322f1d19cd90ae701cea11dc42bb211d ++
      wordBlock 18 20 0x6a56dcdada56b6a6f6b09dac4a9b12b71b5bc89d34276d0bd9ac66d2a3594ae6a065c27372a39cdaba9bd6a91d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m3004.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨99,
      wordBlock 18 60 0xa9bdb295b6b199995e736a291aca56b340f2d09cb4273d2a219dac6a98dc1ad716a1cb4ba56a29716a72b29d12a76b2a11ea8bc2a918ab696c4a8b1bcb14a8c5b5b1b5cc89c322f0c8d932366ca46340add09c342f0d1bcb4b4bd19cf115c66641a075701ce911eab196c073b1323115ec5c599994681c1aa656ae95c1a8a745aa0f0b132b40a8 ++
      wordBlock 18 1 0x1a95b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m3004.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨101,
      wordBlock 18 60 0x6b68696d4a9bc2c272c5b534b4a664619992676b1a076689c1c076702b5c27072a25cdaaa5c5aa11ea9bc6a918b1326c4cdb1bcacdaac42b716d6c6d732035c89c322f0c8d932918cad8740add09c342f0d19cb468968e85aa1d716a9ca8dab19b195cd03c3454a6a9829cd0c5c432159a447aa0f5b1323171666651a070701c29d16a83c32361 ++
      wordBlock 18 8 0xb32b72276d12a744ad66479a9596a999ac60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m3004.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨105,
      wordBlock 18 60 0x736b6a6f6c6d6f42f66a565cda8a56b342f2676b1ada5701d9c5a872a25cb4ba56a29716a72b2a11baa462ada5b09c2c4a8b1bcb10adc456f14a8c5b5b2270ca4632b19cad874270d19cb4689d1bcb4b4bc5c4dc072a846710ac66641a075702adca8ba447aa075ab196c4c8c8d819994681c1aa65706a29d16a83c2c070b132b1158c8d87468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m3004.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨106,
      wordBlock 18 60 0x664619958666499dac6a461a9586ae91c0ad736aa96d6a846ea6f1aa462c4a8b1326c4cdb36ab111bc52a316d6c64631b5cc80d720f5c8d932b19cad8740add1a3b4b4b64561a158716aa98d4a72baa2f1c5c4f195cd152991ac706a9ca88a7442a119c45732159642b9aba1702adca8ba7352a0f5c42bb2360642a19994702a29118a735b468b ++
      wordBlock 18 14 0xa9bd994ae6b685c1a972d29cca8a5b529710aa466c4abca4674b48d2d2994a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m3004.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨108,
      wordBlock 18 60 0xb16af2919ca4774232d2d21915e66461995866649a0766a561aa646b695c4a872a25cdaaa64629d15a81daa918ab696c076b06aec4a8b30ab115bc52a32364c8d9b2b19cad874548d18cb4689d1d3b4b4b66071995c68561ab1d716aa9c2eab19ac5aac5c4dca88a84672119706adca8ba8477115ec84772360d02ad90a8702a2a118c4563468b ++
      wordBlock 18 9 0x295ada5c4a9713a50ba9710b06aac273b10aec4ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m3004.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨112,
      wordBlock 18 60 0xc9bd7291dd08cf42730656c19920664c22f608d902da510bd844c9113344daa85b5a1a1b880d6223489bc62da5900ce4236918ca4b4b932b7111bc456f1712c83d7215ec8d932631d02b74689d1a3b474ed2d2c1cd60ae94474b92a371713c65732231cac74195e08bd423a5116ae1a1e888d64233930af115c0657022f1888c622f18a877474b ++
      wordBlock 18 8 0xc646815ab08e8c4dab89bd64c29c52bb20f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m3004.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨113,
      wordBlock 18 60 0xc98d8295ec657b4233076b02da5840ba16d6872b6223688e824033908da44c892d2f115bc52a316d6c5c4b1918c6d732364c8d9b2918d01cf4270d12a34b4b073582ba511d2e10a88a9962ba5902a3195c056b018d60657823a510bc8454b8687a1cd0908ce42f292a224aca932a310acd1a2018d008bc042f0116a21cacc447b17161132b474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m3004.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨114,
      wordBlock 18 52 0xc607b2636d08d842f5136a32235ca56414a80b69442f612d2e23a08b19640ab908db14a8c5b5b1958c80d72b61d09c34548073582ba5842a2468b92b371713056b018d608bd423a58687a223592a2317100656023a01152045a8872b310aec8d8340ab0665022f18735a22318a8771158d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m3004.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨115,
      wordBlock 18 60 0xb6864ca9c647b2235c98d416d606d701dac089c022f608e9029180ae844270116a610ae872b62035888da2631908da44c8936ab16d6c64632035c83d7211ec89c32364ca4632b61d02b747490735a4a8d92b37195cd152815ac0635822f510bca1a1e92b2317100634022f0113221cd488bc22a19c5c5b474a08e8445aa888c622f18a8772361 ++
      wordBlock 18 4 0x735623a48ae9240ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m3004.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨116,
      wordBlock 18 57 0x4dabc647b291dd08cc15ad05b582da5136aa14a885b5a1a1b902ae4a89930b7115bc52a316d6c65634632d19cb4689d1bcb4749d2d2c1cd60ae94474b842a240a8c5c4f2b1d0635823a50a564454b116ae1ca8888d64232908ce4a88930ae4ca8c5c40195808bc023600a56044c892a2f111ec5c5b2360d02ae1cd68a8772361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m3004.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨117,
      wordBlock 18 60 0xc657b4273d2d2019180656c1b5c076b023a4116a446f211d284b4b136aa102e852a21a1b86d72223488bd240ab908da4a8992b2714a8c64631b5cca4634749d1d3b4b4b842a223a1918cf1713c657015ac0a56442f21152e1a1e908ce42f292a224aca930ae4ca8c84642360868721cd4c457b2360d1d28199408e84454a116ab2118c8d87468b ++
      wordBlock 18 3 0x1d13074402da1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m3004.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨118,
      wordBlock 18 60 0xa4744da8ca4774232d08cf468d052a01b5c076b02da5112a045ad11d284daa8686e22f488e822ba18b196403392b264cadc52a31712c6d732270c8d932b61d00cf4270d1d242ba5842a240a8918ce4a8dc5c4f195cd152b463308e9442f2116ae1ca8888d6423292a224aca932a310acd1a20199008e8045a8872b3211d0665045aa88bc72361 ++
      wordBlock 18 2 0x52b7195a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m3004.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨119,
      wordBlock 18 57 0x210ac88e97191eca5641dac0b6944b4b85b5a1cad88e822c65902ae4a89c52a316d6c5c4b1958c81d74270d15234672d1a274b4b073582ba5842a22a658ae9644ca91a2e4a8dc5c4c15ac0635823a50a56442f21152e1cd090bcb10acc5c40195808e8045a8872b222f092a2f111ec5c5b2360d02ac23611132b2361d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m3004.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨120,
      wordBlock 18 58 0x73562ba4c656b4236d18d82da10656c22f608e9042f61133445a912d2c4daa852a216d688bd222f689bc640ab908db102ec80d720f5c8d9344a8d1a3b4749d2d2c1cd6842a240a8c5c4f195c056b018d608bd61a1e888d642f292a224aca932a24cabc8564195808d821cd4c42bb236008e8445aa888c62a1dc45632361d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m3004.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨121,
      wordBlock 18 59 0x223a48ae924032908d7191e089c022f60b69445ad11d284daa85b5a1a1b86d72203588bd22a1b8ae862da5900ce4ac9930b716d6c64632364ca4634270d1d241cd60ae9623a1918cf1713c657340f0d18cc15ac0635823a5116ae4232908ce4ac892b2b115cc5c4018d008bc044c88735222f0c447b1716d1d2823a11152a22f1c84632361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m3004.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨122,
      wordBlock 18 60 0x136b415ab08e8c4dab872af195ed09cc15ad0656c19920664c1b5c08d902da5116b614a88686e1b5c8ad862da5902ae4236c52a31918c8d932918d15234632d1a274749d1d382ba511d2e10a8902a2468bc5c4f195ccac7423a51152c45ab8687a1ca8888d64232908ce4a88930af2119115221a1c870b24c2ac457b236008d8445aac84632361 ++
      wordBlock 18 1 0x1dab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m3004.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨123,
      wordBlock 18 60 0xca56c4da8c657b4233052a0195b066481b5c076b02da5112a045ad136aa102e8686e22f488e822da5900ce423692b264b4bc456f14a8c81d72364c8d9b4033d09c34749d1d3b4b4b0ae94474b842a223a18a9962ba592a37195cd19cc15ac08e94295910bc8454b872a242f292a224aca0664023a0116a21cd4c457b474a08e84454a116ab474b ++
      wordBlock 18 3 0x32634c656b195b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m3004.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨124,
      wordBlock 18 60 0xd08d814ac0635714acc88d72635ca4774233d1a3414a808bd82da5112a044cd136aa14a885b5a23a08b696423692b264cadc446f14a8c5b5b20f5c89c32631d00cf4689073582ba5842a240a8918ce4acdc5c4f2231d18cc15ac0635822f508e9445ab8687a2235908ca423392a2310acd1a20199008e8045a8872b022f1116aa223188bc62a1d ++
      wordBlock 18 2 0xc646b191b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m3004.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨125,
      wordBlock 18 58 0x735714adc52bb195ec98d4195b06d70227008bd82364113361a1b872b62035888d24033908db16d6c5c4b1918c80d720f5c89c32364c98c72918d02b74672d1a274b4b07358474b9132a4a8dc65732231d03c018d60657822f510bc8454b8687a2235908ce4ac8930ac22f01132222f08a867171608bc444ca888c62a1dc8463474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m3004.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨140,
      wordBlock 18 60 0xd0bdb44a9d12b5179326869295e509cf14aed09cf468d28474ada5306acc429316b5115e4606926764a56d2da5501cd474e52d2d4c2dc456f16d6c5c4b2364c8d9b4073d02b74689d1a3b4b4b25e4c9c2e4b19b1713c8bc74673250b09a1e46079195e4a065281d530ac9a1c2a8651c2c518cb10aec457b211d2ac74aba5316a8c63346571474b ++
      wordBlock 18 6 0x45e49199248d912366c52b72274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m3004.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨141,
      wordBlock 18 57 0xca88336a1295e2b6951918466412270498d9295b509c1474ec52a31712c64632075c857b2364c8d9b2918d02b74270d12a34672d2d2c9c2e306a0c4ca4a9952d66501c34673250b0942e25e40979426c60ab182ae80c42b46079195e499c12675c42b3468825c58c5a8470b12c65519cb111ec5c58aba5318cd195c519cf2118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m3004.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨142,
      wordBlock 18 55 0x14275d08d94da8c52bb44ab25b58ada5310b4ca8b481d52360509c14b4bc52a31958c89c32b61d09c344a8d1a3b4a8b266509c2e306a0c68b4665123614a9954070c5c4c942e25e409a1e26c60a6354607926754a0752d604b5854670c5c4347482ac651958c42bb2360d02acaa1d470b9474bc45632118d02a3468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m3004.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨143,
      wordBlock 18 60 0xd12a744ad32a351794c52b89792276b0a6362ae91195a489c126764ad854270519d94749c83d7211ec89c32918d02b74270d0bc34672d1a27468e244609994270b923614b1994070c657340f0250b8979426c609b1e298d4ab18460792635499c1281d4a5652c604b5854670c45731710298c4aa1951d2b111ed1d28aa1d465731118c84632361 ++
      wordBlock 18 2 0xc52b72676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m3004.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3004 : BetaIrreducible29Modes.m3004.Ranked models[3]! BetaPrefixes.p331 28 58 :=
  (((((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows6
