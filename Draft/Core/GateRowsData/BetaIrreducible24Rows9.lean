module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows9

def input0 : Chunk := ⟨106,
      wordBlock 18 60 0x6a561ab596ae91c488712a1c88072649ca8972d2dcdaaa40ba90f6a446e94a8a540296d6a734a9cd5a74429daca8076a0f6a846ea4c9a9336a501b03d6c4c9b1336c500c40bb10abc446f115bc45731280c4a1b1300c4d8316d6c64431918c656320f5c846f215bc8d9326f1ca4632958cad6740add02bb4488d1d234b4b642b9ca8ba83d710ae ++
      wordBlock 18 60 0x68571ad607264691aab1c4340f16457191aa676a9a15969235ada16b691c15b706a5c5487256dcd92a46b296d2a5bdaa48dab692c0f1b0bdac429b16a6c6f1b2442c913b30b6ccadb3443191bc92372548c9a3726f5cac632b58cad934236d240f4913d2d274b5b642ad91ac652a1991066561999266d719ba4676519dac68075a035682b5a918 ++
      wordBlock 18 5 0x19d6367581ad6373646a6cc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨108,
      wordBlock 18 60 0x6aa25ab596ad85aba36b695c033701d9c1ad7210dc8807220dc99372a26901ea40ba911ba52a29500a70b29d10a744a9d15a8076a119a846ea500a9406a918ab192ada5b01dac1abb30ab102ec42af115cc4a031360c4d9b14a8c5c4b1958c6d73215ec8d932958cad674033d056f4280d18cb4689d1d234b4b701cdca8ba8477115ec84772360 ++
      wordBlock 18 54 0x67582c715a46aac710b1c471b60671919daa6ad8291aba56b69710a5c4aa5adb09cec42bb16aec5adb1c4ac910b246ecd10b36af1266c656f2488c9523291dcad6344abd152f4903d244f491bd256f4b48d2d274b5b640b9915e646ad94a8664419958666499a1c66d71a01d680d5a0766a201a9186a561aa64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨112,
      wordBlock 18 60 0x8bd422f608d9023660932424cd096b4295b0b69444c911334454b116ac45ad12648499312d2e101e842ba128684bda16d68686e1b5c870aa1cad880762035883d622358a8722ac98b696402b900ce423392a264ac992d2e4cadc40bb111bc4d9b1712c846f2364c8d9b2631d00cf4073d1a27468ed1c4b474e868721c2c8a86710aec457b211d ++
      wordBlock 18 60 0x4e8813a30b68c4d93840aa1792c40ab274c056ac18d5076a81dad08e8c25050a4742b64109cc44ce1240c4d92136ae142e88e9624858b1922d64902ba423591a26468e92d6f1912c644f195bc657b2234c89932635c99db26f5ca4772b64d08cf4273d0c0f448dd12b7454bd18c74903d244f491bd256f4b5b04bd81366056b416d6065781992 ++
      wordBlock 18 3 0x15031334613a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨113,
      wordBlock 18 60 0x1256c499012d2e102e85b5a1a1b8687a1b5c8734a2234888da226088e822a1b8a8722c658b6964033908ce423690a0242f29122244a891b2a46f292a224ac892d2f102ec42b310adc456f1306c4d9314a8c5b5b1712c64432075c856f215ec89c32300c8d932918d00cf4073d0c034488056a0199008bc023a010bc044c8868721cac90bc31716 ++
      wordBlock 18 50 0x4c181cd2109cc44ce1334a13a0850ba23a58b1922d64902b64688933432234c98db2688c9a37274eca56f2b64d08cf4236d09cf4710d24034902d24434912d246b495b04bd8136604e8013a4056b016d60634818d606d701d9408bd823640932025ad0a4602da5109c0454b116b446f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨114,
      wordBlock 18 60 0x1132444cd1152445ad1256c499012d2e10ae84a02128684bda16d68687a1ca8872b61cd587652201d880d62235889c222f588bda23a0898c62b598b1964236909c24a89930b7102ec42b7111bc4a031284c4d8314a8c5c431910c64631958c80772260c98c72749ca4634270d12234548d1a3b4749056a0199008d8045a88a8664a8bc42bb2360 ++
      wordBlock 18 50 0x1344c4d9086e824031ca0774235d18d41ba4113384dad84e82142e8ae922da4908d71913c88d72635c98db268dcac632b60d0c0f454bd18db4903d2443491304bd813a004e9014a805b5818d60656c1d9408bd422f608e9024c90933425480952425ad0a4602b610b694427010bd844a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨115,
      wordBlock 18 60 0x933425a909bc429180ae84427010bc842f61132444cd1152446f2125684992136aa101e842ba128684bda1a1e86d721cad873421cd2880762035888d622f68ae862c2d8b2b642f2913224a8992b224c2dc40bb10adc4c1b1364c5b5b1712c64431918c807720adc8d932631c9d272918d09c34672d1d2418d008bc042f01132242f0c42bb1716 ++
      wordBlock 18 58 0x84e8a1ba204e882a60846b24031049981cd0073541daa0ad902da410c004749852ba1ba4876aa23a48a87a2ac88ab322da4900d640ad902ba423591bc64d92c49831266c5b4b215cc88d7248dc94032635c9a372b64d08db4500d1c434900d24434912d256b4b4904e90199206d701d94076b02260089c022f408bd823a40932024c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨116,
      wordBlock 18 60 0xa4602b610b694427010bc8454b116ac45ad1264c4b4b84a0212f6852a216d68686e1c2d8734a201d880d6226088a0222f68ad662da5900ce40ab908ca423390bda44a8913224a1b92a224a8992b224aca932af1360c52a316d6c5c431910c9d272918cac674033d09c34488d1a2347480656022f008d8042f01132242f092a2f1716c84772360 ++
      wordBlock 18 51 0x213a286e8813a206d804d93840aa1a6089a2240a9c6d801306056ac1cd0076a823a309414291d10c0044ce136484dab842ae23a5892022a608aa222b609286a4d92c499b2235c94032548ca4772959d08cf4303d240f4913d246b495b04d8015ad06348195b0664c22f608e9424c8095202549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨117,
      wordBlock 18 60 0xae8442f211324454911b2846f212568499212d2c4daa840ba123484a021a1b8687a1b5c888da228089bc62a1b8a8722b598ae864033902ae4233908da428090bca44a892a264aca930ae4cabc40bb10abc446f115bc4d831366c52a31910c84672300c8d932366c9d272918ca563402bd00cf4488d1a234689d1d23474e08d821cd492a2f474a ++
      wordBlock 18 60 0x86e8813a2074404da9076a82500094042da10b6904300114004b491364a142e85b4a1c2b876aa23a48aa222da4910ae463691a271266c85732234c89932488c95232688cac632b64d08cf4236d09db454bd240f4913d246c136604e9014a8056b0191006460195b066481b5c076501dac08bd0236408d9823a4093242549096a426f10a4602b59 ++
      wordBlock 18 4 0x744c4d101364613a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 38 46 :=
  ((((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows9
