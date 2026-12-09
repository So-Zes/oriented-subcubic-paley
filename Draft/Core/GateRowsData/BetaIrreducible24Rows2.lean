module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows2

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xd6a435ad0e34839920ed84554915b4458d116348595b1664859931765063a4193346549196b466ca1a56c6b4c8c0ba32368ca023ac98f2a63cad8f34a523494a125a1b96a265ac997352601d98a12648d99b2a6a1b9aa266a8c9ab2a6c2dac1dab0f6ad102b446ad326b902af18abc64b41dad11bb5112d501b7352dd13b846ee11db9b2ae902 ++
      wordBlock 18 45 0x2602b9b0aeb075b447833a50dbc45794163585b5c1ad2e32858d8da36f18dbda528695b5a5a1c96a32602d982b6668d9aa226a8b9b0aa6c2cad416b6f1adbdab900af196d303b511ad6d6b610ee503b9c4ae840ba402e903ba462ecd50cbd833660ce8834c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m2515.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x741cdd07676201d8817620dd9927664dda6476a25dd94786b5e48d7a109e8857aa31eba4ac99ab4c9ad402b902af18abc64b41d2d076b446ed440b5112d4c9b5406d503b5b46dcd2b7352dd13b846ee11db9102e444b9116e4cdb9416e6cabb19330adccc0b3306ccd933366cda273712ced875284d5a275712d82b76285d8d93648dd9d2b691a ++
      wordBlock 18 51 0x1bda1b5b52e303ce217511edad29b4856e215bda576119e1aa7a10dedaaac3c6b2f6ad416b6f1adbdabc65b491ad446b5b5ae302b940eec65cca173881d45735286d5d33595bd6d2f5b5cd8c0f6305da40f6918dac6b6b4b6c1d9b1ad6d205b4a96e119b8806e205b9926e999bba16ee89bda2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m2515.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xdad2c33660ce8835ad0e3483b6114bd052f61552458d11656c599318e9065491953065ad19b28695b1a6486b4c8c0ba32868cbda34a98eb263ca98f34a503394a02528495b465a1b96b265cd297352628499b2a6a1b9a8726a8c9ab266aca9b0b73300ccc0b3306ccd933481cdc4b3b61d456f5280d4a135711d5c4b60add846b6284d8c0b668d ++
      wordBlock 18 52 0xed985d938c3c73885d447b515ed82ac33a50dbc436f60f5843da5155305b5c1952c6da51b6aa30368c3da34858d8da36f6943da528695b5a56f6968725a8c96b326a1a9aa226c2a9b3573285cd2033485cdd3b3880ce2075286d4c1b5500d540f5710d5c5b5b5cd8c0f6488d94176688da2176903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m2515.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x35e44d79235e50d9133686cdb1b36e90dd9439400e5ad3a468eb1a3ac6ceba44c0b932664d8d937494e10138424e1193b614f1893c644f5853d62540cd5274558d9567655d25581b5656d601d58911681a5a10168425b0b56c64cc2a730adcc2bb3280cdc4b3b61d446f515bd4a035300d52075913d82b7611ad8a176302d8d936485d9d2b674c ++
      wordBlock 18 51 0xb9064d8d73885d447b554cd952f6b4a2c0d8b50536870e5033a40cedaa4c0d930764d8c53a664f195584656d71602d5a10d6b495ad2f3285cd217515cd4a1b5716d62075b4bd6d335b5cd8c0f654cda40f6b592d0a4b42e2d400b5012d6a4b5ad2d8d8b7922e408bba12ee90bda235400d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m2515.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x2ac60ab192ac6caba12ae90c42d31220c5a8316b4c63631bc8c79232d2d16d64607918404644119584656d1dac498d52636499d9281d4a46129584a5652c644b5852d644b6954632519c14672519d9474952101495b530a94c2d84bda1a1b870b61ca8872b21cd2888da226088a0222f68b6964233909c2428090bc24a8992b264b4b930ae4cd2 ++
      wordBlock 18 57 0xc71131e411c62475822a8c8ab2097902ad90aba02ae8cc4c831a24c6f131c411990471811d12476a92d60518c547485210948435244d4d128499a1c2a870ae1cd08735623608a8722a1e8a9922a888ad922d6492b20942d250b894a82540095a825b58971225c589792268789b1b26d709ba429400a5ad298d4a6f12a864aa1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m1057.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x4b1812d644b6954632518d94670519c946f251d2548405256d4c2d536a9902e642b590ae646b59990666499b5c66e91a01d680d5a0ad6a101a9186a991aa896ad65aba16ae91c02b700cdc073702b5c99272a25ca8b72d2e901ea40ba9076a446e9c64a734a9d10a744aa01da83daa11ba9326a500ab182ac64ab196c033b03dac488b1322c4c9 ++
      wordBlock 18 50 0x49b22a01cb34451d62b334518d2474411d124a0794631664499a666a999aa88701d5c91072641c99372c6dcb49a40ae9c60a81d2a4c8ab2b6ada4b01d6c489b1236c503b32b6cd10b344d16d646079184046441195b470b51d64476b12631498d52670499d927494a06d281d4a4612958⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m1057.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x952425ad0a4602958109c042f010bd844c9115204549116b448d21256e128084bda1a1b868721b5c870b21ca8872b61cd2888da228088bda2a1b8ad662b618b6964233908da427090a024a8892a264a8b92b2a4b4b930b6901ea40ba9076a446e911ea52a29c64a73529d10a744aa01da80d6a075a846ea11dab192c02bb01cec0f2b1222c4c9 ++
      wordBlock 18 48 0x52baccd104d9824c8112b444ce12640499384982126686e921d64876aa2a1c8aa222ba48b5924d92a42ba9cd0a9236a4c8a9416c0abb1226c4a9b12b6ccadb344c13a4052a015ad0634018d20635819580656c199006648226008bc022f608d80236408e8023a408e9424c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m1057.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x6a201a9186a981aa646aa25ab596ad85aba4700cdc073701d9c0ad706adc1ad72101c88072649ca8872a25ca8b72d2e902ea41da911ba510294a8a71929cd2a73529d10a744a9daca8076a076a83d6a4c9ab182ac64ab196ada5b00cec4a8b1322c4c9b36ab102ec457316d6c5c431712c5c5b201dc8567215bc8d832364d00cf4688d1a274749 ++
      wordBlock 18 39 0x1981e66d6da95872641cb4972d6e9c60a744e9dada847aa4c8ab0b6ada4b10aec5a8b30b6cdadc40af10abc4d8316d2c5bdb2235c8bc32636c99db4035d0bc34632d19db468dd1c4190ae646b59990666499b5c66e91a01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m1057.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2515 : BetaIrreducible24Modes.m2515.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span1057 : BetaIrreducible24Modes.m1057.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)))


end Seven.GateBits.BetaIrreducible24Rows2
