module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows16

def input0 : Chunk := ⟨246,
      wordBlock 18 60 0x1634859031644c595b1664864851a52869581a6486b4c8c2ba322e8c8da32f68d2063a818ee863cad8f34a528094a1a52d4958c65a1996a0e5ac997652601d98a0266ca9aa266a8b9b0766c2d9b236b02eac2bab0f6ad0a6b4a9ad402bcd2b43dad11bb5326d903b8076e0cdb846ee485b9236e4c9bb33064cd8ca1a5cd49ab32b501b5406dcd4 ++
      wordBlock 18 52 0xb632ab8f2b407ad2860d40037a116e445b9416e9065001a20c69031a6aa33648dbda3c85943da56d696d725ba4982b663649ad6eb6f6ae34abc2db4c02e300b9076e42dba32ae8d2ba40eec2dbb2b6edaa0ca1832f60d20435010d68438d20e64839aa0ed843ba10f688536414e505501155245791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨247,
      wordBlock 18 60 0x1552456f115e4459031664863a4193206505196b466ca1a10869021a468694a8c99a32f68ed863ba18f0b63c62940ce52d494bc25a1b96b265ad196bc6601d99b2a6a1b9ad726c2d9b32a6cd2ac19ab076ac99ab4c9ad416b842ae40abc42af34ad033b41dad903b644edd12b8076e4c8b9b2ae842bb18aecd2bb4145993973526accb7352e505 ++
      wordBlock 18 52 0x8c33a30d69435ad81bb60cc35050f6945246155645b5c16e505ba3196946dad8c3da32d68cd9236f68f69650f694b425b5996d725b61980b66364ad3c6bda5b406ed240b491ad300b5c5ad8d0b90b6e642b9c0ae840bb0b432460c99832f60cc1835490d58435a10e10839920ee8452d414e9054c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨248,
      wordBlock 18 60 0x1520455011620c59031656c599218910635c1941465ad1a408691a1ad32302e8c8ba32368c91a32808cd9a34818ea063b61949125280968725a8396a2e621c9891262809a86e6a8b9ad326c2dac0bab066ac1dab266ad402b902af0aabc64af44ad11bb4912d274b5c46d843b640edc44b744ae01db8912e51dbb192ed021664eb501b41cee11d ++
      wordBlock 18 60 0xdc046ba39422e515b982ae6a43ac696e0ab14d705b9316e8c65a51a20c69001ad2c6d951b6946dad8c0da33648d8da36818daa63a648f696521c952265b5c96e4e5c1c9719263649922266899a9126b5b9b6566da5ad99abda5b406ed300b80b6e42db96b6e702ba06ae843bb0b432460d20434a90d40435ad0e40839920ed843da2149105274 ++
      wordBlock 18 3 0x68ab8c53ad832⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨249,
      wordBlock 18 60 0xe34839920ee84528414b5053a4153c457911656c59901921465ad19b28674a1a32869921ab306b4c8c8da32808cd9a3b618ee865033949125280968725a8c96b465af497652621c9923666ca9a86e6c859b236b02eac19ab076ac91ab266ad102b445ad6a6bc64af196bcd2b4912d843b9236ec45bb194336694a125cd498a126a8cb7352e445 ++
      wordBlock 18 38 0xb591ae02b0d21435a00dbc438f216b305b9116e505ba41a10c69901a6aa363696d72608d982b663649ad2eb6f1ae34abcadaf696d676b61ced8d2b8196e1adb96b6e840ba32aec1cbb2b432460d32435490d68435a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨250,
      wordBlock 18 60 0x1891063a41911464851941469028c2ba32368caba3a818eb263cad940ce524494a025a1b96a065a8496a265ac996bc65d94980766a199aa126c8d9b2b66cd5ac0bab0aeac3dab429ad102b445ad2a6bc2aaf192bc65af44ad033b43dad11bb4912d903b744ae01db8336e902bb192ec65bb334599319336328694a1262849aa32e445b9336e505 ++
      wordBlock 18 51 0x2d83216a1067aa9435a60d5b606c34450d3c435050eb245b9416e8c65a51a6a86ac91ae9236f68ebc63da5943da56d695bda60ad9833666c9ac1d6b6f6adc0ab840b406ed0d6b6102e489b9c0aec1abb0b432860cbd833a00d32435ad0e4083992149d0528414bd853a4152045903166485d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨251,
      wordBlock 18 60 0x1a468695b1ad3230ae8c8da32668cd9a34818d2a63a818eb263cad8f34a524494a1a5481958c65a1c968d25a8196a265ad196bc6601d989126a1b9b0b26c2d9b236b02eac19ab076ac99ab4a9ae10abcd2af44ad0f6b49d2d843b7112dcd2b744ae01db8336e244b9216e48db9b2ae842ba40aec44bb18aec64bb32864cd8ca1abc62b41cee4cd ++
      wordBlock 18 59 0x2d31e0d3c03ad10ebc6bc850d3c435000db583ac914c18535c1540056d616b445af11940069001a46233648dbda3c85943da521c96d725c1c9759260cd98d926b4b9ad6eb4f1ad99ab6f6b435ad6d6b5c5ad8d0b990aecad0c91832f60cc1834810d2a434c90e10838d20e408524414bd856d11610c58d21656c63641921466ca1a1086902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨294,
      wordBlock 18 60 0x6f689d24476649da4376e4de01d782b5e48579235e8437a409ea64ac0bab076ac91ab266ad0a6b505ae40abc64af44ad0f6b446ed4c9b5b46d843b640edc44b744ae48db9326eccdbb40b3364cd2073681cdd9b5113d49d35286d52075903d644f60add856f6364d92176505d9a276702dad31d0737610dd993b8476e4cdb941730aecca1b3366 ++
      wordBlock 18 37 0x1ed5cadeab5af16f695da1c77111dd9278695e95b7a6a9eb4b7b6b6b1adad3c6b6f6adc4abda5b5b5ae1adb9b26ec2dcd8db3a81ced93514bd4bdb595bd6d735b63dad2db0766c6b5b2466ca19b4816e649ba64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨295,
      wordBlock 18 60 0x74a11d88076641da8476e51dd94786b5e28479215e91a7aa11eba4ac0bab066ac3dab266acc1ab445ad402b842ae40abc42af34ad0f6b4912d274b5402dd94b9236e4c8b9402e6caba40aec45bb32b30adcca033364cdd3b3766d456f5274d4a035306d82376364d921766cada40b691adad336b5c6e109d0737610de842ccc1b3366d4a136284 ++
      wordBlock 18 50 0xad696e1956d215b9126f695db5c78695e5ad7a56dedac7b6b6b116acbdab5a8ad6b6b706af696d11eb4c1ad4c8b5bcad6f6b5c4ad716b86b6e702bb6b73036cc3db32f6cdbdb3912d447b52f6d59cb56f2d5bdb595bd6d335b5cdad2f6b5b6c0b9b0666c6b5b2466c999bba46f189d274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 96 104 :=
  ((((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows16
