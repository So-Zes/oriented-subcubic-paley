module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows5

def input0 : Chunk := ⟨16,
      wordBlock 18 60 0x5256d4b4b530b5901e656a19880664419958666a19a6466e919dac68075a03568695a9186a561aa646ad65ab616ae91c075709c1c5a872221c99072d2e902ea42ba90f6a446e9440a52a295a8a5b5a9910a76529daca8076a065a846ea270a9182a470a9336a4f1a9402a519aa462ada5b01d6c0abb09c2c470b16a129584b19590ae72a2eac65 ++
      wordBlock 18 45 0x12a7452b254cd5a4e82c68eb1c4513604699126c94a8c52a6451b2546ce64981939064e8193a86656da15b69695c5ada42b69260a9236c113b1236c913b32b5101e440b9162e45b5919104656d1c2d48d8127494a10128704a8652c1d518c54749521014948⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x4610118d0464411cd4476b1201d4898128404a4612a194b0752d64509c1463151b294749521c9495a530b5901e66101999266d719ba467651a01d680d5a0766a101a8706a461ab596ae91c27072101c842721c1c87272649ca89a42ba90f6a51029518a5c5a9cd2a76b2a01da81daa270a9182a4cdaa462c270b0bc2c4cd519c9474a642ba911e ++
      wordBlock 18 53 0x12acc4abd14ac965182ac85b1a251cd2476491daa49b252a3151b2548d0524414b496499992ae65101a460691c1a48d69685ab5c6b691c440711c1c4ad716a5c91072529c95a72d2690ada718a9daaa9236a676ab0b6accdb02b6c489b1236c4a9b12b6c5a9b1b26c712b2322cd02458b9167645b591716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨18,
      wordBlock 18 60 0x500cd462a51b2947495206d48405252d495b52d2d9076646b594a866649999368075a07668475a1a5686b5a8406a461a9586ac65ab596ae8dada5700cdc0767022dc270721c1c993726a9cb4ba41da90d6a43da911da54029518a5c5a9cd2a80d6a11ba9102a4c8a9406a519ab696c0abb09c2c440b1222c4f0b19c92958518c94c2a72a2ea11d ++
      wordBlock 18 46 0x4a8cd946069522c7114686d1c1d476491daa499992a1b523414a3353349926664aa1944067649a1a369221a5a5696b5c44072d6e9066a4c5a9460a718a9daaa80cea488ab075167645b5917164606d18d0464411c2a470b52260489c12360499d928404b0752da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨19,
      wordBlock 18 60 0x49bc527494a06d2b594ad852c6451b2946f25206d482b5210d494a52d2d902e641d9915e652a19880664419958666499ba4676b1a0736a461a9586a991aa896ad65aba4700cdc843721cdc992726a9ca7372d2e911ba52a29500a64429c2ca734aa073a9402a518a9466ac64b01dac0abb046ec488b1326c500b36a9aba1701cdc0ab72a2ec073 ++
      wordBlock 18 60 0x661cdaa44a591a966645b491792473491d62476491daa48991227449b252a1b4a9912b644b07146c951bc54913529cd4cd2649999d92676a9a15e68e91a5a16a871ab5c71521c5a9a419a9266a4c4296d2a819aa264a899aa2f4a8c02a318a9222a676ab692c113b16a6c676b1b26c6f1b244d102e458b91636459d91910468711cd4475912676 ++
      wordBlock 18 2 0x655812af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨20,
      wordBlock 18 60 0x4a10128704ad852c1d4b5914033509c146ca51d25481b5252991ab652a195a86610198806664d99a868075a03568475a1a5686b5a8706a201ab596ae91c033702b5c270716a1c8407264e911ba510294a8a56a29c64a744a9daca846ea440a9116a465a91c2a51db01d6c11bb09c2c488b12a2c4c94b195463251d29a0756ae86a075a8476ac65 ++
      wordBlock 18 46 0x52b2516d245e4918d24686d1a64473491d9249b252a1b4a99146c951bc54a3364981939064e819daa69695ab5c72529c95a72d25cb93a444e9115a49829712a644aa48dab076c113b1b26c6f1b1c4ac913461011990470a91cd4475711d64476512260489c1281b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x642ad94a8656a19880664419958666a19ba467651a1a5686b5a8406a461a9586a991aa896ac65ab596ad85c0757022dc270716a1c88872641cb4ba43da9116a52a29518a56a29716a64629c64a744a9d94a76b2a065a83daa11ba847aa460a91d6a4c8aa462ada5b02aec270b0bc2c440b1222c4a8b13c2c5a8b19c919584a5612c6572a2eac65 ++
      wordBlock 18 50 0x4a9111a44469d126ceb1c451360469911b5b471111c62473491d124a991464252341491352d6d4cd26419993a86656da15b69695a8886aa31c5ad736b690ada718aa48db044ec8c8b244d167645b59171646341191047191227048d81267649d252870509c146ca51d254842525219076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x48075203548d8127494a8652b614b0752c2d4b5914631518d946ca51bc947495252d4c2d6407994a866461999266d719ba4676b1a01d680d5a9186a561ab596ae91c08b72221c992726a9cb4ba40ba90aea446e94a8a546296d6a64429daca8076a11ba9336a4f5a9402a501b02aec0f5b1222c4a8b1326cdaa465612958642b9aba172a2ea0f5 ++
      wordBlock 18 60 0x4ab312af465582968651e454ac968c61a560728c6a689b1a3ac71144d811792473491d624764926c94a8c546c951ea949035244d9b1b67649a15b69235a5a16b691c548716a5c91372529cb5b7364a90ada76aaa0cda8c62a41da9236a900ab692c113b0bdac48db12b6c5a9b1b26c6f1b240ec91344079102e458b9163645b591910473511d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨23,
      wordBlock 18 60 0x4b0752d64500cd427051b294749520ad483352101487252529495a6447991ab6646199926664d9d94681d9a11d68695a8706ad65aba46b695c033701d9c27072101c8427264dc9aba43da9116a51029716a734a9daca80d6a11ba8982a270a91c2a4c8a9402a518a9476a918ab476c076b09c2c2f0b11c2c672b34494632530a9aba1a447aa11d ++
      wordBlock 18 50 0x4ab312af44b3314ac965182a666b1c09162a4686d1d92476a926c94a86d46c9528cd4cd264999944069695a5ad6ad71c5ad7244dc94a72569cb4972e4e9306a4c5a9460a718a9daaa99dac113b1b25167645b5917164606d18d0464411b5c470a91c2d473511d644898126f149d252b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 8 16 :=
  ((((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows5
