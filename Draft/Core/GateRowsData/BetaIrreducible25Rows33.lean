module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows33

def input0 : Chunk := ⟨18,
      wordBlock 18 60 0x4b5852da5518a946ca51d2147495206d4833521094c2b530b59076642ad91ab646b598406644199926664da07668695a1ad6a461aa606aa25ab19700cdc0767022dc1ad721c1c8727264dca8972d2e9076a435a911ba44769440a52a29d12a7456a01da81daa460a9322a4f0a9406a518a9476ac60ab696c033b046d2958518c9ca8ba8476c4c8 ++
      wordBlock 18 46 0x45ea94711a519acd11458a91712463491d6049981274849d8146c8523414910646a99a60669999b5b66e8daa887286dca7272d6e9066a547a9c60a76aaa41da9222adadb044ec489b3442cdad45b5917164606d1840464411c2a470b5281b4a07528404a1c12c1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1084.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨19,
      wordBlock 18 60 0x4a06d2d604b58546ca51bc9474951d39482b520cd494a52569901e640b9915e662a19918666499a1c66991a0766a201a9186a98daa646aa25ab59700cdc0767022dc1aa721cdc992729cdca8972d2e901ea40ba911ba52a29500a54629c64a7442a119a9326a500a9406a518ab192c02bb046ec4c9b36a91c2c4a561474a6ae85c07372a2ec073 ++
      wordBlock 18 60 0xa833117aa66c419ba268071a15c6a911cb92a8072a4cc45b4917664611918d2470ad1d60475891daa499d127484b07146c951bc548ca524419066641cd91aa6644d9b5b6a871aa886ac61ab5c6ad81c15b72441ca33a406e9066a46b2942ea56b29d13a76aaa01ea81d2a488ab18ec0f1b044ec42bb32aecd10458b9181b460791910499d926f1 ++
      wordBlock 18 1 0x126cc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1084.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨20,
      wordBlock 18 60 0x4b591467051b2947495206d4832520cd4840525694c2b530b590ac646ad9880662a199926664d9b5c66e91a1a5686b5a8406ad65aba0700cdc075721c1c888722a1c99072649c993a446e94a8a56a29c64a72b29cd2a744a9daca8076a065a846ea440a91d6a4c9a9476ac64ab696c033b01d6c11bb12212c6551d29a0756ae85c1aba8476ac65 ++
      wordBlock 18 49 0x117aa51e45a15c72d69cb91a8192a4ccb3222cd90458a916d245c491792463491d92476a1266551b2546f1646a9991266e81aa8c6ac6dab5c7064dca7072c6dcb4972e4e95ada71829d90a83d2a488b03c6c113b1416c5a94606d1840470a91d94499c126754b0752c2d4b1812d61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1084.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 18 60 0x5256d9076646b198806646199a866e519ba4681d9a1a5686b5a8406a461aa606a991aa896ac65aba0701d9c08b721c1c88372221c8ab72641c9a872d2e9076a435a911ba510294a8a54029518a56a29c64a744a9d94a8196a076a8466a460a9196a4c8a9406a519ab192ada5b01cac11bb16a129584b195467266641a075702adca8ba81d6c4c8 ++
      wordBlock 18 50 0x45ea128c851c469466b344518d2464491c62476411da84999526744a1d52d5851b2148d05244d4da8536b5906666999aa8c7052dc913a419a951ea56b69c60a718a9cada9236acadb044ec5adb3342cd13459d916d645c59184047651267649d2528704b58546ca51d214840521094872⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1084.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 18 60 0x4a0752c1d4b0b52d64518c5463651b2946f251d2149485252d495a5256d4c2d642b591ac662019918666499b5c66e51a01d680d5a8806a461aa196aa25ab596ae91c08b72201c883722a1c99272d2e902ea446e94a8a54029518a734a9d10a76b2a01da83daa119a846ea4cda93c6a500a9462c0f5b12a2c4c9b133526314a56190ae72a2ea0f5 ++
      wordBlock 18 60 0x66e89c991728c5cb92ab23516d245c411792463491d60475891d92476a927604a0d546c951e4948f252441915b646a99a1e68235a1596aa21ab186ad81ab637052dc9107244dcb4a72d6e94aea56b29daaa807aa0cda83d2a485a9236a4ada9686ada4b03c6c113b1226c4adb32b6cd10b344d162e458d916d6460791910470b51d64498d92761 ++
      wordBlock 18 8 0x6468aa0cca869117aa4758d4791520c59b60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1084.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨23,
      wordBlock 18 60 0x499c126f149d25281b4a07529184a5652c1d4b0b52da5519c146ca51d25481b520cd4842530ad4c2d646ad91ad6646199926664d9b5c680d5a07668695a8706a461aa606ae8daba4700cdc076706b5c84072109c872a41da9116a446e911da51029d12a8076a076a91c2a4c8a93c2a505a9476ac60b00cec11bb11c2c4c9518c9aba1a8476c4c8 ++
      wordBlock 18 45 0x2a0cc45ea9274c51e45cb91a5199162a45c491c604998148d0669819a6666c6d9b1e7064dc9107244dca7072d25cb93a419a951ea71829c62a76aaa41dab692c0f1b1416c5a9b3442cd13b36b516d645c59181b463411910464611c2a470b51d64476b12635⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1084.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 18 60 0x518a9467651d2548335210d4948530ad4c2d64079902e6457991ab646b599106646199926664d9a1c66d71a07668695a9186a991aa896ae8dc033701d9c843721cdc8807264dca7372a25cb4ba407a902ea52a29500a71929d10a744aa01da80d6a073a8466a500a9462a519ab192ada5b046ec1abb14011c2c4a5614632530a9ca8ba8476c073 ++
      wordBlock 18 47 0x117aa66e89c089a8192cd11458a9166645d991846474491d60499992748524419066646a9aa1c6aa21c910a419a942ea56b69daaa9076a435a9222c113b11cec489b1416c5adb3442cd13458b9181a460791910470a91c2d498d527494a06d281d4b0752c2d4b5812d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1084.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨25,
      wordBlock 18 60 0x4a56d2d61519d946ca51bc947495206d482b521014843521c1494a5252d4d4a536a9901e642b5915e646b198a8668719b5c681cda0ad68695a1ad6a101aa636ad65aba0700adc0337210dc870721cdc88872641c992729cdca8872d2e902ea41da94a8a56a29c64a734aa065a81cea445ab192ada5b11c2c488470b12c6566641aba1a81d6c073 ++
      wordBlock 18 57 0x148d17064517aa66e89a15c72e469466a8072a064a9332cc88b36411766475891d92499952c1c51b2546f1646a99a1e669999ba06a215aa1b6a9c1aa886aa31ab5c7056e9066a71829ca8a76429daaa76b6a01ea9222a48da9696ac63b03c6c42bb12b6c5a9b32a2ccadb36a1162e4606d181e461011d94498d9267049bc52761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1084.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 10 18 :=
  ((((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible25Rows33
