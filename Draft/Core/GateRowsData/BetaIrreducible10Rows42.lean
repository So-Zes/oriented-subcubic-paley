module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows42

def input0 : Chunk := ⟨343,
      wordBlock 18 60 0x2de48b7a22dea8bb6135204d584358d8d7123686cda3336c4cdb1b39074e48539234e50339530e58439630e58d396b4e6ca39c28e7923a86ceb184d8b936364d99936764e0b939414f0b53d645604d58465634559535656d5d9459b2968405a565695b5b0756c2dcc99b3285ccd933712d49135300d4d13631ad9a2366ca3540d3846d8a176302 ++
      wordBlock 18 40 0x2ebc766a82d504b6f62ea24baa12eb84da1336bc4eac94e6493da54f6b556f25635959125a309694b5b6b73264ccb9b32f6cd9db36a8cdb5b370ad499352b0d4bdb5330d4d735670d5b5b56f2d5bdb629d2d204b4a92d6b4b636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨344,
      wordBlock 18 60 0x396b4e68d39b28e70a39e34ea1b3ac08eb8a3ae30eba23ae9136464d99936764e5053c644f6893daa558d9564455d25574c55dc558135610159135650559435656d5c44571515cd157651660d59b29681b5a1016c64cc0bb3161cda073689cdc0b3761d43c75159d5a075689d827760add9a1766cad9c08b42e3540cd7943ac693d6159d3330a9 ++
      wordBlock 18 39 0x3505e2ebc750d62d318b5a52dbd8baa12eb84db844f505694b5b6ab3036cc19b3076cc28730b1cd9db36a1d41db50f6d454756d6d5d10b4812de48bb0235204d63635bc4da1b368ccdb1b36e90e41d390b4e48539234e503⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨345,
      wordBlock 18 60 0x3ac08eb4c3ae28eb8c3ae70eba23ae9136364d99936764dd2539024f0b53daa558d95644559c157495606d59035644d59435654d595b5704d5c44571515c64573455d1359b29695b5b0b56c645b59330adcc91b3266cca033712cdd875113d446f515bd4a035300d59d35681d5a275710d827760add8a0366cad9c28d7944e1193d6159d336302 ++
      wordBlock 18 47 0xbaf12ebcb30b5d8ca8b6f62ea04ba892ea84bae136a24db8436e70e78239ea8ea893ae08eb844e6093d415a30968ca5a52d6dadcc44b3236cc9db32c6ccb9b3676d444b5246d4ac352f2d5b5b6112d84ab62c22d8b8b7922dea8bb022ed84d71036e90e6ca39c08e70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨346,
      wordBlock 18 60 0xd4d5360cad84ab614bd899363432d204b4a92d400ba262ed84bba4350ccda1b36c4cdb1b36e50dba43940cea1b3ad30eb8c3ae70eba44e5053c2d4f6893daa5604d581b560cd58405650d59535656d5c135754d5d635a10169595b0b730adcc4ab3246cc99b3364d41d35113d45735173d49135344d823760add8533615bd8c0f63443540d681d ++
      wordBlock 18 60 0x4e0d539714e6156cc2cc2d752c62d200b4c12d4a0b5412d584ba362ea84bace2eb98d4c1353c4da1336b24db3336e10e42b39324e50b3a82cea883ab2538c14e54539924f0953da55614158f1565cd59925a16168c25a329694b5a615699d5b3296cd25b52d6da25b6b7306ecc1db30eacc44b3264ccb9b32f6d43cb5112d45335154d499352f6 ++
      wordBlock 18 1 0xb4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨347,
      wordBlock 18 60 0x36c4cdb1b39034e41d39234e50039610e585396b4e6ca39c08e78c3ac08eb0a3ad30eb8a3ae70eba24dd253c2d4f1813da24f6a9564455d31575155dc55c44571515cd15765166ca5b0756c2d5b1916d5ccc99b3285ccd9336a9cdc4b3761d444f511bd45735244d49d35313d4d135363d4dcf5689d5b476303d9b2b670a35e513d61d4c0f6285 ++
      wordBlock 18 39 0xbb4159eab32b5d4170b6f12ea04ba892ea84bae63ad2d36f14f3493d414f6956d955b6b73036cc1bb3076cc3bb3264cc9db32e6ccbdb3751cddc75264d4ac352f6d8990b42d2de48ba262ec08bb6135610d6f13686cda33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨348,
      wordBlock 18 60 0x390b4e48539234e54c39630e58d396b4e68d39e34e7954d8b936464d99936764dd2539024f0b53c604f1913da24f6a9563655bc557715606d59035644d59435654d595b5704d5c44571515d1357651660d5a409691a5a56d6c2d5b1933161cca033285cda073761d43c7511bd456f5244d4c035344d4dd360add856f6689cc2a7611ad8a17668d ++
      wordBlock 18 46 0x35670b4c62d504b6f62de94d4c935858e4c94f69556465595956d65a309694b5a61569925b52d6dadcc0db3066cc1db30b1cc9833264cd9db36d6d43db5153d499356d6d844b612ad852f62a5d8ab4b4812d2a4b5002d6b0b5ad35204d50035610d6d135bc4e41d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨349,
      wordBlock 18 60 0x3686cda3336c0cdb1336c6cdb9439034e41d390b4e48539614e58d396b4e68d39b28ea1b3ad30eba44d8b936364d99936764dd85382e559c1567655b4556f156119660d59b296902cc5873246cc99b3364cdc4b5074d42c750f1d444f511bd45735313d4d0f5373d5c435712d827760add856f6364d9a1766cad9c28b42e4e11b5303d85736302 ++
      wordBlock 18 50 0x35b39585e5a6ab632a2d504b5612dbd8bae635324db8439324eb0b4e1b938d64e64939aa55b59581e5615958d65664968c25a32968d25a6096992cc2c73264ccb1b32e6cd9db36a1cdd075153d45535264d49c352f6d5b5b6264d8b08b4812d2a4b5ad2de48b7aa2e898d48135bc4d712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x26e509b9c300cd1656480d5276149dc54d4b89bc62ca5900ae40f29332a4cea28468a91a2b688c1ac32e31115945d454274842a614a985b4620f28b38895ad25e549a1b26c6ca6362a86cab1b2ae90c42d310b8c5ad318d4c63646075195b470ad1c2d498d9295b4b58d4635519d947498686e1cad8734a223688bda2a1b8a87a42f692b3a4c2d ++
      wordBlock 18 3 0xc78d481d240a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2388.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x888989b9c459411656461411856461611d5c488d522704a161402b509c14c6886b5a2c258b2822ca5908ae4488912a246ca93220a7322a468c1ac31630cb8c5353222e2250b495ad25c4897922686c9b1b2a878ab1b2ae90c42d316b526364a0792d64518d946768686e1cad888da2a1b908d6423692b3a4c2d256b097104b1814670872a222f2 ++
      wordBlock 18 7 0x2102b84b4a142d87056201b880ce2223⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible10Modes.m2388.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨3,
      wordBlock 18 58 0x9123644ad26078991831c211d5c48075203549d852d59509c2121e850ba16d68807622a08aa662ca129cc8a7a22a468c7ac32e30cdac445651d51531b14d4c842a614a986a661ad188b8a2ae28abc8942d26c68c42d310b8c635499d126764b1914635518d94749888da423690bda4ac9932a497104607a42f22ac68aba251d321ca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible10Modes.m2388.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨7,
      wordBlock 18 58 0x508d5460e850ae1c15912a4cb0b4714122355252e12d68b0962ca08b2964488912a24c8829cc8a7a22a468c58c336b11951509d14c6c535321a9986b4622e289bc8942b250b495ad25c489a1b26c6caa1b2ac6cc42d4656d1c2d498d9281b4a0792c64519da1cad888da4235908da4a89930b497102ac612c6092a20c5ac4656622f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible10Modes.m2388.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨8,
      wordBlock 18 60 0x912b4901e29074a51832c20cb0a32c2d201d480d52858520cd494b8407a102e852a2201d8aa622af18b286442b928ce4cca933a8a73231e30c7ac32e311951531b14d4c842a61a998ab88942b250b495ad25c489a1b26c689b1b298d8aa1b310b4c42e316b4c6354606d2674499d9295b4b59146768734a4ac94a564aba246565474c872a61cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible10Modes.m2388.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨10,
      wordBlock 18 60 0x26c409b9426e70c50b314a0cb0832c2ccdaa440b9115c480d528354a1612870521c21ad68aa822af18b0962ca5900ce40f2910ae44889332a4cea28468a91a306b0cb8c465451b59501d214a986a661ad1883ca2ce2250ac9a1b26c6caa1b2a878ab1b2ae91181b4656d1c2d4a06d295b4b58e1cad8734a22368a87a423692a24c42b4a5664a88 ++
      wordBlock 18 8 0x300d522768704e1c15903da4af1240b89528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible10Modes.m2388.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨14,
      wordBlock 18 56 0x71225c5ad72236a27445959423352d2d9a5c66e71a0b16a275c9aaa51ba94eeb03aacceab34ad175152d319099652a5a1a26a669c27472e3294e9a5b46a91aab38aad1ab01b2c27446075195b470ad1c2d498d926764a06d295b4b58d4635518d94c2d66655a0746a991aa66701da911ba744ea074706aaa0f1b03caa11a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible10Modes.m2388.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨15,
      wordBlock 18 60 0x4b0954033508cd4b4b652a19856661799898669719b9466e71a3a56b695c27072221c8a8726aa905ea41b2906ea435a9518a5b5a9710a64429c54a71b29d18ab462c12bb0bcac468b1422c6cab1bc94b4c68e89c274716b1cb8ca8bcaa6f2b01b2c46cb11d11c2d498d926764a0792c64518d94c2d66649aa66a446ea074a846d2670a7442c074 ++
      wordBlock 18 9 0x1c3aa48d8d2a1b71235c5ada9bd91656460b92235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible10Modes.m2388.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨16,
      wordBlock 18 60 0x488d52c1d4b095482b5252d4b4b64179985068675a3a56aa61aa996aa85ada5a41ba94eea54a296d6a7152a518a9bc6ad18b142ec528b14ad195146d654c6c535319099652a59899662a5c274716b1cdaca43a694e9a5b46c2744606d1c2d498d9295b4b1912d64518d94749681d9c0a9702b5ca89a81daa0f6b03c6c0f64a5652c606a9829d10 ++
      wordBlock 18 6 0x71635a5a54ad6dc48d712b51616⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible10Modes.m2388.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨17,
      wordBlock 18 60 0x71235c5ad4b565985e66e519b9c682d5aaa172221cb8aa417a94eea5b5a9710a635a9c54a8982c270b1b2acccab34a91751475654b4c531b194a966a65a3a26a669ab9a6b689ca7472e3290d1a43a696d1a73a6a6f2aa46acc6c498d92674499d9281e4b1914635518d9a0766ae91c076702a5c1ad72a26a076a83dac0f1b03d92d6151d31aba2 ++
      wordBlock 18 2 0x49896c70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible10Modes.m2388.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨18,
      wordBlock 18 60 0x45959483352d2d4d4b66159985e68275a1a56a275a99d6aa65aaa1712a1c9aa729c29468a5b5a9710a9182a4f1a99c2c133b09c2c468b1422c50bb14aec6cab1bcacccab33a9195146d6594a9662a5a19a68e8a94e9a8bcaace24606d195b470ad26364a06d281e4b58d4636530b591aa666499995702b5c1ad72a26911aa446d2670519c2a0f2 ++
      wordBlock 18 5 0x1999ab09dac2f645859162e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible10Modes.m2388.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨19,
      wordBlock 18 60 0x4ad6d2b63689991b5c520cd4b4b641799b9c6a1c1a8986aa61aa99722a1cb8aa417a906ea435a9518a54a29c54a9182a6f1ab386c133b142ec52bb1b2accca45d45195146d654c6c652a59899662a5ab9a6b689cb8ca53a696d1a73a6a6f2ab38aad1ab01b2c274499d1281b681d9aa646a999c07672a26911ba81daa0f6646b1474c6ae8a9cd1 ++
      wordBlock 18 1 0x2c533⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible10Modes.m2388.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨20,
      wordBlock 18 60 0x716b52835520cd9a5c66e71a19d68e95a89d6a675aaa171221c4a872e2a946ca71b2a270a9bc6ace1b14a2c6cab332accea45d451b59475654c6c535319a99716b1ca7472e3296d1a73a6a6f2ab38ac2744606d181d470ad1c2d499d1281b4b58d4c2d642b591aa646b59995702b5c1ada446e9cd2a744d2c60b03c9467451d31aba2a83caa11a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible10Modes.m2388.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨21,
      wordBlock 18 60 0x458591656488d52a604b095482b520cd494b52d2d985666179a3a56a1c1aa996aa85c888726a9ca70a54a296d6a5c429c54a71b29d28a93c6a518ab462c468b1422c50bb14aec6cab1bcacd28465451b59509d14c6c5353194a96626598a968e89c274716b2a2f2aa469181b470b526364a06d281e4b1912d64518d9999272a26c4c94a5652c60 ++
      wordBlock 18 8 0xa8c692b5b4ad8dc4ad716b6a676b0bdac6ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible10Modes.m2388.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 129 136 :=
  (((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))))

theorem span2388 : BetaIrreducible10Modes.m2388.Ranked models[3]! BetaPrefixes.p331 0 14 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)))))


end Seven.GateBits.BetaIrreducible10Rows42
