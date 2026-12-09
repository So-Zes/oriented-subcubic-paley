module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows8

def input0 : Chunk := ⟨54,
      wordBlock 18 60 0x93c425a509bc4427010bd843a8112a044c91133445ad1264c49aa126ae10ae8487a128484ab212ae84b5a12f6852a216d6873562035883d6226088a0222f68aa262c1d8b696403390aa24488912a24a1b92a264ac9932b6901ea40ba90aea447694a8a71929caca73569d12a7652a01da9326c02bb00cec075b09c015a808e82a0f5a8476ac65 ++
      wordBlock 18 43 0x2a7412e4e20cd064681ba4094742af10ae8c2ba4111c046c91246c4ac98435a126085bda1a848764a2a8c8b33640ad903d640f691bda4af1932369712a70aaa48daa102ac2db1b26c840b21c2c91304e8013a805b581993066a0227008bd824cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨55,
      wordBlock 18 60 0x1133444f01234848f01256c4b4b842ba121c8487a122e84a1a12ae84b5a1c1c872b61cd287356201d880d622368898226318a8722a318ab262cad900ce4a8992b264b4b932b6901ea40ba90aea435a90f6a510296d6a5c5a9c64a73569d12a8076a073a9182a470a9336a918ab192c02bb09c2c440b11c2c672b332818d008bc044c890bc2c073 ++
      wordBlock 18 53 0x2414b054002318094002ac90abc42b641140046c912408491a12b26136484d9a16ae882b6236488d9a2b5c8ad8e2b648b23640ad902ba40f690aba9c62a9236a8f0ab2b6accdb12b6c6c9b2322c8d0b23cac900b2442cc2d04b58136605b5819180656c226008d9824cd093c424f50a3c029180a56c4270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨98,
      wordBlock 18 60 0x6a865aa636a991aa896b695c033701d9c843721cdc9927264dc9ab729cdca89a435a911ba447696d6a70b29c64a744a9d15a8076a076a9336a4f1a9416a51dab192ad1db03d6c1abb1326c4cdb30ab102ec42b71286c4abb135cc4d9b16aec5b5b1712c80d720f5c856f2364c8d9b40add052f4632d1a274b4b642b9c073a8476c073c42bb211d ++
      wordBlock 18 43 0x1ad5ca5eab4af1649999d92676a9a1a36a56dab5c6b6b69266a56b69daaaa46eadadb0bdac5adb18cac6c9b1bc6c913c499b2234c8993248dcad732b64d053b42aed0bdb46f1d1bdb4913d252f4b5b6457991ad66649999366871a01d681d9a1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨99,
      wordBlock 18 60 0x6a98daa646b695c033716a1c843721c9c88872641ca7372d2e90f6a445a94a8a546295a8a5c5a9c2ca734a9d12a7652a065a81cea11ea8982a445a9322a918b00aec2f0b16a2c6cab1bcaccd2c40bb10adc445b12a8c4ab31300c4d9b16d6c82b7211ec89c32364c8d9b2918d00cf414bd0bc34b4b66641a075701ce911eab196c073b13231716 ++
      wordBlock 18 36 0x6b5719c62d2341906669695a8886aa31c910736b691ada9696a6f6b244312d6c83db22f6c92372766cad732b63cad93414ed24434b5b640b994a8656a19a1c66d719ba4676519dac68695a1ad6a1c1a918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨101,
      wordBlock 18 60 0x6ad65aba472101c842721c1c87272649ca89736aa902ea445a9500a54629716a64429cd2a76b2a01da81daa11ea89c2a2f0a9182a4cda93d6a500aa462c0f5b09c2c2f0b1102c470b1336c6cab1bcacdaac40bb10adc4a1b12aec4c031318c5b5b1b5cc807720adc83d72364ca4632b59cad8740add0bc34689d1d2590aea447ac4c8c42bb1716 ++
      wordBlock 18 55 0x1ad5ca5ea994606b2159066649999d92676a9a06668235a48d6b691c47071225c48d712b5c5a97244290d5a9236ada4b16a6c6c9b1bc6c8c8b2343122ec499b162ec8237248dc92b72518cad732b64d00db40f6d0c434549d18c74910d2d25901e641d99840666499b5c66e919d94676b1a07668981a8406a461aa89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨105,
      wordBlock 18 60 0x7220dc888722adc990a435a90f6a540295a8a5c5a9910a734a9daca8196a0f6a846ea2f0a9116a465a91d6a4c8a9466ada5b01d6c11bb09c2c2f0b13c2c500b1b2b10abc445b115bc4a031284c4aa312acc4c7b1360c5b5b1918c82b7211ec89c322f0c9a272918ca5632b19cad87408bd09c342f0d1d274b4b66641a07572a2eac65c5c5b2360 ++
      wordBlock 18 37 0x19c62b1c472a8c64199a15b6aa31c94b736b691ada718aa5a5a9bdac113b244f12d6c6d6f248dd03db4913652a195a8665619ba4676519dac68695a1ad6a101a9186a561aa646ad65ab616b695c075706b5c842⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨106,
      wordBlock 18 60 0x712a1c8807220dc99272d2e902ea435a911ba52a29500a546296d6a734a9daca8076a11ba9336a4f5a9402a501a9bc6c0f5b03dac11bb1222c4a8b1326c4cdb1b2acdaac407b102ec42b7111bc4a1b12aec4c031318c4d8316aec5b5b2035c83d7215bc8c032318c8d632631c9a272918ca5632b59d022f4280d1a274b4b642b9c0ab72a2f10ae ++
      wordBlock 18 60 0x6852e97aad2bc593606858dac85728c6c310b3235915b676499daa68235a48d6b691c14b7056dc94a7252dc95b7364a90d5a76aaa2f6a8c62a48dab336ada4b0bdac429b1b26c6f1b240ec913b32b7208dc92372560cad732b64d0c434636d1bc74711d244f494bd2d6d94a866561999266d719ba4676519dac680d5a8806a461a9586ae91c488 ++
      wordBlock 18 1 0x19163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨108,
      wordBlock 18 60 0x686b5a8806a461a9586a991aa896ad65ab616b695c033712a1c843721cdc888722a1c9927264dca7372d2e901ea40ba9076a446e9518a70b29d12a8076a035a9406a505a9466a51dab192ada5b06aec488c40bb10abc4a0312a8c4c03135ec4d9b1918c8d9b2958cad672b61d00af4033d052f4280d1d274b4b701cdca8ba8476c073c8d8340ab ++
      wordBlock 18 40 0xa5eaaa701b0c42c711649999d92676aa91aba46b69266a5c4a9c2aa8696a5adb044ec5adb1c4ac873c499b1766c88d32488c95232636cad732b64d053b46a9d252d902e6457994a866441995866649999366d71a073681d9a1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 32 40 :=
  ((((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows8
