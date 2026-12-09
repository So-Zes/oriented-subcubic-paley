module

public import Draft.Core.GrownWordWitness

@[expose] public section

/-!
# Enlarged-square witnesses for square words, group 2 of 4

The seven assignments in a row handle the long state and the six
possible source pairs of an alternating square.
-/

namespace Seven.GrownWord

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨49,3,0,false,false,0x4ae56c0c555186142210d84e084122ad0b208cec28901ca6a001⟩
private theorem c0 : decide r0.valid = true := by decide +kernel
private def r1 : Entry := ⟨49,3,0,false,true,0x14a586c02b4a1861ccb10d8772c4122ad33208ceca89014d41001⟩
private theorem c1 : decide r1.valid = true := by decide +kernel
private def r2 : Entry := ⟨49,3,0,true,false,0x1cca16c050885862540b0d8ab42c120a814208a9950902a653001⟩
private theorem c2 : decide r2.valid = true := by decide +kernel
private def r3 : Entry := ⟨49,3,0,true,true,0x1ccb16c0732c58625cb30d8972cc120ad282084e96090216b3001⟩
private theorem c3 : decide r3.valid = true := by decide +kernel
private def r4 : Entry := ⟨50,1,0,false,false,0x28ce16c0a815186146140d82a828122a10a2084f084901406a001⟩
private theorem c4 : decide r4.valid = true := by decide +kernel
private def r5 : Entry := ⟨50,1,0,false,true,0x252ea6c00ae61860d7280d894ba8122a06a208a84c49021cc1001⟩
private theorem c5 : decide r5.valid = true := by decide +kernel
private def r6 : Entry := ⟨50,1,0,true,false,0x458b6c0870858628ce18d83585012146142084f02c9021c13001⟩
private theorem c6 : decide r6.valid = true := by decide +kernel
private def r7 : Entry := ⟨50,1,0,true,true,0x252b36c0842c5861406a0d84f160121477020874acc9014625001⟩
private theorem c7 : decide r7.valid = true := by decide +kernel
private def r8 : Entry := ⟨52,3,0,false,false,0xca146c0330518615c210d8570841222c0a20889828901ac6a001⟩
private theorem c8 : decide r8.valid = true := by decide +kernel
private def r9 : Entry := ⟨52,3,0,false,true,0x15c586c08b3a186103710d8ac4c4121a86a2086b1a8902ccc1001⟩
private theorem c9 : decide r9.valid = true := by decide +kernel
private def r10 : Entry := ⟨52,3,0,true,false,0x15c216c0b0b85860558b0d88b02c120cc14208c9d509022613001⟩
private theorem c10 : decide r10.valid = true := by decide +kernel
private def r11 : Entry := ⟨52,3,0,true,true,0x5cee6c0a54c586202b30d88c2cc1222ce8208571609029733001⟩
private theorem c11 : decide r11.valid = true := by decide +kernel
private def r12 : Entry := ⟨55,0,1,false,false,0x57a16c0a74058608b010d8888a8121182a20868684901180a001⟩
private theorem c12 : decide r12.valid = true := by decide +kernel
private def r13 : Entry := ⟨55,0,1,false,true,0x2c66a6c088851860c4310d88d0841229d01208560c4902222a001⟩
private theorem c13 : decide r13.valid = true := by decide +kernel
private def r14 : Entry := ⟨55,0,1,true,false,0x20c8b6c0b119586106650d8ad176121aa532086862c9022214001⟩
private theorem c14 : decide r14.valid = true := by decide +kernel
private def r15 : Entry := ⟨55,0,1,true,true,0x2c4736c0b11cd8620c8b0d855994122c473208ad1cc9011d58001⟩
private theorem c15 : decide r15.valid = true := by decide +kernel
private def r16 : Entry := ⟨59,2,1,false,false,0x211546c095e0586147a80d85a3a812168ea2085032890257a1001⟩
private theorem c16 : decide r16.valid = true := by decide +kernel
private def r17 : Entry := ⟨59,2,1,false,true,0x21d586c084551860aaf00d85ab08122a1a12085a3a8901332a001⟩
private theorem c17 : decide r17.valid = true := by decide +kernel
private def r18 : Entry := ⟨59,2,1,true,false,0x2a1a16c099595860aac10d88756012140d32085ab50901418b001⟩
private theorem c18 : decide r18.valid = true := by decide +kernel
private def r19 : Entry := ⟨59,2,1,true,true,0x287ae6c094e4d860d8f10d82abc0121c57320871560901332e001⟩
private theorem c19 : decide r19.valid = true := by decide +kernel
private def r20 : Entry := ⟨62,2,1,false,false,0x207656c08ae0586223680d88cda8121e96a2087a5289015721001⟩
private theorem c20 : decide r20.valid = true := by decide +kernel
private def r21 : Entry := ⟨62,2,1,false,true,0x223586c08d6c5860c4f00d831d08122b5a12087a5a890235b1001⟩
private theorem c21 : decide r21.valid = true := by decide +kernel
private def r22 : Entry := ⟨62,2,1,true,false,0x235a16c081d958622b810d83136012152d320854b50901598b001⟩
private theorem c22 : decide r22.valid = true := by decide +kernel
private def r23 : Entry := ⟨62,2,1,true,true,0x235b16c082e4d86235b10d8313c0122c5b32084736090159b3001⟩
private theorem c23 : decide r23.valid = true := by decide +kernel
private def r24 : Entry := ⟨65,0,1,false,false,0x1ae16c0972858621ae10d8983a8122e0ea20873284900bb0a001⟩
private theorem c24 : decide r24.valid = true := by decide +kernel
private def r25 : Entry := ⟨65,0,1,false,true,0x216b16c099ac586216b10d853584121dca1208b83c490250ea001⟩
private theorem c25 : decide r25.valid = true := by decide +kernel
private def r26 : Entry := ⟨65,0,1,true,false,0x2140b6c09889586162250d85354c12138132085354c9016654001⟩
private theorem c26 : decide r26.valid = true := by decide +kernel
private def r27 : Entry := ⟨65,0,1,true,true,0x262336c09502d862140b0d8508cc1216233208508cc9013a58001⟩
private theorem c27 : decide r27.valid = true := by decide +kernel
private def r28 : Entry := ⟨65,2,3,false,false,0x338a86c05290586188940d86112812316aa208c22a890308a1001⟩
private theorem c28 : decide r28.valid = true := by decide +kernel
private def r29 : Entry := ⟨65,2,3,false,true,0x1d4706c0729c58613a680d8c5aa81216641208ce29490188b1001⟩
private theorem c29 : decide r29.valid = true := by decide +kernel
private def r30 : Entry := ⟨65,2,3,true,false,0x284616c0ce29586308a10d8611501221693208b8c60902a8cb001⟩
private theorem c30 : decide r30.valid = true := by decide +kernel
private def r31 : Entry := ⟨65,2,3,true,true,0x184716c0c6c4d861ca710d8b996012316a5208751c090028f3001⟩
private theorem c31 : decide r31.valid = true := by decide +kernel
private def r32 : Entry := ⟨71,0,1,false,false,0x22ae16c0163058622ae10d8234a8122bd2a20843584900eb0a001⟩
private theorem c32 : decide r32.valid = true := by decide +kernel
private def r33 : Entry := ⟨71,0,1,false,true,0x290f16c01ab2986220f10d883284121e881208b03c49023233001⟩
private theorem c33 : decide r33.valid = true := by decide +kernel
private def r34 : Entry := ⟨71,0,1,true,false,0x654b6c08c89586222250d83a04c12158132084354c9015654001⟩
private theorem c34 : decide r34.valid = true := by decide +kernel
private def r35 : Entry := ⟨71,0,1,true,true,0x222336c08d02d860e40b0d88329412152332087a274900eb18001⟩
private theorem c35 : decide r35.valid = true := by decide +kernel
private def r36 : Entry := ⟨71,3,2,false,false,0x2b4446c0d6251861ea410d8d1aa8121e44a208662a8901e88a001⟩
private theorem c36 : decide r36.valid = true := by decide +kernel
private def r37 : Entry := ⟨71,3,2,false,true,0x358946c03ac61861aa710d8ad10412346aa2087910890198aa001⟩
private theorem c37 : decide r37.valid = true := by decide +kernel
private def r38 : Entry := ⟨71,3,2,true,false,0x2b4416c0429858610a650d881a4c1235694208d625090068cb001⟩
private theorem c38 : decide r38.valid = true := by decide +kernel
private def r39 : Entry := ⟨71,3,2,true,true,0x2c4716c06a9c58610a4d0d8b11cc120eb18208ad11090058f3001⟩
private theorem c39 : decide r39.valid = true := by decide +kernel
private def r40 : Entry := ⟨72,1,0,false,false,0x217616c0b823586162d40d853328122e08b208a168490139aa001⟩
private theorem c40 : decide r40.valid = true := by decide +kernel
private def r41 : Entry := ⟨72,1,0,false,true,0x2a6316c098d6186263580d8981cc122e62a208b98c4900ba81001⟩
private theorem c41 : decide r41.valid = true := by decide +kernel
private def r42 : Entry := ⟨72,1,0,true,false,0x2e08b6c099d8586217610d850b5012162d4208b822c9013113001⟩
private theorem c42 : decide r42.valid = true := by decide +kernel
private def r43 : Entry := ⟨72,1,0,true,true,0x260736c0b98c586316318d898d60121d518208728cc9025073001⟩
private theorem c43 : decide r43.valid = true := by decide +kernel
private def r44 : Entry := ⟨78,3,0,false,false,0x322d46c01aa3586199610d8b16841206a8b208d132890235aa001⟩
private theorem c44 : decide r44.valid = true := by decide +kernel
private def r45 : Entry := ⟨78,3,0,false,true,0x223586c03a561861aa310d8b18c4123562a2081a1cc902b281001⟩
private theorem c45 : decide r45.valid = true := by decide +kernel
private def r46 : Entry := ⟨78,3,0,true,false,0x1a3616c07a585862908b0d81aa2c120e4d4208313509003513001⟩
private theorem c46 : decide r46.valid = true := by decide +kernel
private def r47 : Entry := ⟨78,3,0,true,true,0x6873ac07a8c586220730d8b18cc12157182083a5609005873001⟩
private theorem c47 : decide r47.valid = true := by decide +kernel
private def r48 : Entry := ⟨98,0,1,false,false,0x210a16c09aa058626a810d850150121d9aa20870284900d98a001⟩
private theorem c48 : decide r48.valid = true := by decide +kernel
private def r49 : Entry := ⟨98,0,1,false,true,0x26ab16c09aac58626ab10d89aa04122e4e120862ac490252ea001⟩
private theorem c49 : decide r49.valid = true := by decide +kernel
private def r50 : Entry := ⟨98,0,1,true,false,0x21c0b6c09589586210a50d85a84c1216a132085a52c9013354001⟩
private theorem c50 : decide r50.valid = true := by decide +kernel
private def r51 : Entry := ⟨98,0,1,true,true,0x26a336c09a84d8621c0b0d85a8cc1216a332085a8cc9013c58001⟩
private theorem c51 : decide r51.valid = true := by decide +kernel
private def r52 : Entry := ⟨100,0,3,false,false,0x22cc16c018ba986294e10d8b33841205cea208b31709015c0b001⟩
private theorem c52 : decide r52.valid = true := by decide +kernel
private def r53 : Entry := ⟨100,0,3,false,true,0x19ab16c078ac5861e2b10d8782c41223081208d2a849005cea001⟩
private theorem c53 : decide r53.valid = true := by decide +kernel
private def r54 : Entry := ⟨100,0,3,true,false,0xe6256c0570b9862950b0d84252c1235113208398cd1023a16001⟩
private theorem c54 : decide r54.valid = true := by decide +kernel
private def r55 : Entry := ⟨100,0,3,true,true,0x1160b6c05702d86063730d8330cc120e133208398cc9023a98001⟩
private theorem c55 : decide r55.valid = true := by decide +kernel
private def r56 : Entry := ⟨103,3,2,false,false,0x23ca86c0d4c51862b4410d8662a8121e88a208d1aa89010d61001⟩
private theorem c56 : decide r56.valid = true := by decide +kernel
private def r57 : Entry := ⟨103,3,2,false,true,0x156706c08f2a1862c4710d87a20412198aa2087a90890346aa001⟩
private theorem c57 : decide r57.valid = true := by decide +kernel
private def r58 : Entry := ⟨103,3,2,true,false,0x156416c0ad18586323250d88324c12358942083ac60902068b001⟩
private theorem c58 : decide r58.valid = true := by decide +kernel
private def r59 : Entry := ⟨103,3,2,true,true,0x2c6716c0b11c5862c44b0d8234981223ca8208559c09022af3001⟩
private theorem c59 : decide r59.valid = true := by decide +kernel
private def r60 : Entry := ⟨104,0,1,false,false,0x2e0a16c099d05860acc10d850ba812162ea208b8284900dcca001⟩
private theorem c60 : decide r60.valid = true := by decide +kernel
private def r61 : Entry := ⟨104,0,1,false,true,0x1ab16c094151860a9710d853304122e0a1208625c490162ea001⟩
private theorem c61 : decide r61.valid = true := by decide +kernel
private def r62 : Entry := ⟨104,0,1,true,false,0x2ac0b6c0b989586215a50d85844c12131132087302c9025054001⟩
private theorem c62 : decide r62.valid = true := by decide +kernel
private def r63 : Entry := ⟨104,0,1,true,true,0x15336c098d4d861610b0d898198121d533208728cc9025c58001⟩
private theorem c63 : decide r63.valid = true := by decide +kernel
private def r64 : Entry := ⟨109,3,2,false,false,0x23a686c0d5151861e3010d822250122cc8b2088e9a8901ad61001⟩
private theorem c64 : decide r64.valid = true := by decide +kernel
private def r65 : Entry := ⟨109,3,2,false,true,0x226706c0332a1862ccb10d8ae204122ccb32088e908902ccb1001⟩
private theorem c65 : decide r65.valid = true := by decide +kernel
private def r66 : Entry := ⟨109,3,2,true,false,0x15d016c040c8586103250d81724c120889420889960900668b001⟩
private theorem c66 : decide r66.valid = true := by decide +kernel
private def r67 : Entry := ⟨109,3,2,true,true,0x2ccb16c0b32c5862044b0d8b32cc120cca8208899c0902ccb3001⟩
private theorem c67 : decide r67.valid = true := by decide +kernel
private def r68 : Entry := ⟨110,1,2,false,false,0x58416c0a42518623c680d8302a8122c08a208a42a89008ce1001⟩
private theorem c68 : decide r68.valid = true := by decide +kernel
private def r69 : Entry := ⟨110,1,2,false,true,0x220716c01aa6186157300d83aa0812290aa20868484900c0b1001⟩
private theorem c69 : decide r69.valid = true := by decide +kernel
private def r70 : Entry := ⟨110,1,2,true,false,0x32a56c0881858623c410d83aa6012290942088314d100c4cb001⟩
private theorem c70 : decide r70.valid = true := by decide +kernel
private def r71 : Entry := ⟨110,1,2,true,true,0x20c4b6c0881c586220710d855cc01215730208aca9490152f3001⟩
private theorem c71 : decide r71.valid = true := by decide +kernel
private def r72 : Entry := ⟨113,0,1,false,false,0x214216c095085860ad010d8508a8121622a20858528900b80a001⟩
private theorem c72 : decide r72.valid = true := by decide +kernel
private def r73 : Entry := ⟨113,0,1,false,true,0x214316c0950c586214310d859908121d1a1208508a8901622a001⟩
private theorem c73 : decide r73.valid = true := by decide +kernel
private def r74 : Entry := ⟨113,0,1,true,false,0x260cd6c0b999586166650d85294c1213a532086222c9016214001⟩
private theorem c74 : decide r74.valid = true := by decide +kernel
private def r75 : Entry := ⟨113,0,1,true,true,0x2e31d6c09722d86260cd0d8529cc121d473208611cc901621c001⟩
private theorem c75 : decide r75.valid = true := by decide +kernel
private def r76 : Entry := ⟨113,2,3,false,false,0xa7846c05350586305540d8a2328123315420806ba89033b14001⟩
private theorem c76 : decide r76.valid = true := by decide +kernel
private def r77 : Entry := ⟨113,2,3,false,true,0x14d4d6c0135c58602d5c0d80a3cc12260c120886b089031b2a001⟩
private theorem c77 : decide r77.valid = true := by decide +kernel
private def r78 : Entry := ⟨113,2,3,true,false,0x14d416c0c559586305610d8cc55012260d32080b570902ad0b001⟩
private theorem c78 : decide r78.valid = true := by decide +kernel
private def r79 : Entry := ⟨113,2,3,true,true,0x4af16c0c554d8604d710d89436012028f320829e10900ad33001⟩
private theorem c79 : decide r79.valid = true := by decide +kernel
private def r80 : Entry := ⟨114,1,0,false,false,0x21c216c095851862a0548d85a8281216a0a2087028490252ea001⟩
private theorem c80 : decide r80.valid = true := by decide +kernel
private def r81 : Entry := ⟨114,1,0,false,true,0x210b16c09aa618626a980d8501a8121d2b3208702c49016941001⟩
private theorem c81 : decide r81.valid = true := by decide +kernel
private def r82 : Entry := ⟨114,1,0,true,false,0x21c0b6c09a8298621c210d8518501216a16208b942c900bc13001⟩
private theorem c82 : decide r82.valid = true := by decide +kernel
private def r83 : Entry := ⟨114,1,0,true,true,0x2e5336c094ba986210b10d89aa601213c58208b94cc90252b3001⟩
private theorem c83 : decide r83.valid = true := by decide +kernel
private def r84 : Entry := ⟨125,0,1,false,false,0x294216c00ec058611b010d838350121e22a20878528902314a001⟩
private theorem c84 : decide r84.valid = true := by decide +kernel
private def r85 : Entry := ⟨125,0,1,false,true,0x294316c0ae0c58611b310d8335081215d01208b08a89023a73001⟩
private theorem c85 : decide r85.valid = true := by decide +kernel
private def r86 : Entry := ⟨125,0,1,true,false,0x226656c01519586226650d840e4c122b193208b322c90150d4001⟩
private theorem c86 : decide r86.valid = true := by decide +kernel
private def r87 : Entry := ⟨125,0,1,true,true,0x631d6c00e22d860e0cd0d8811cc122b8b320840c74900e6ae001⟩
private theorem c87 : decide r87.valid = true := by decide +kernel
private def r88 : Entry := ⟨125,3,2,false,false,0x11ae86c021551861ad610d88c5a8121e14a208d2ba8901ad21001⟩
private theorem c88 : decide r88.valid = true := by decide +kernel
private def r89 : Entry := ⟨125,3,2,false,true,0xcaf06c08b561861ad710d854304122316a2088b5cc901ad31001⟩
private theorem c89 : decide r89.valid = true := by decide +kernel
private def r90 : Entry := ⟨125,3,2,true,false,0x1ad616c06b58586103a50d8ca37412350d420846b609005d13001⟩
private theorem c90 : decide r90.valid = true := by decide +kernel
private def r91 : Entry := ⟨125,3,2,true,true,0x1ad716c06b5c5862054b0d88b5cc120e0d820832bc09005d33001⟩
private theorem c91 : decide r91.valid = true := by decide +kernel
private def r92 : Entry := ⟨126,1,2,false,false,0x233426c081d518611ce80d88cda81210b8a2088cda91010b8a001⟩
private theorem c92 : decide r92.valid = true := by decide +kernel
private def r93 : Entry := ⟨126,1,2,false,true,0x20b8a6c08ae61860c7700d854b0812152f32087a50490159b1001⟩
private theorem c93 : decide r93.valid = true := by decide +kernel
private def r94 : Entry := ⟨126,1,2,true,false,0x223656c082e29860e9410d847360121995620854b4c901070d001⟩
private theorem c94 : decide r94.valid = true := by decide +kernel
private def r95 : Entry := ⟨126,1,2,true,true,0x2c58b6c08cda986159b10d831dc01211cd820854bcc901199d001⟩
private theorem c95 : decide r95.valid = true := by decide +kernel

def entries1 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked :
    (entries1.all fun e => decide e.valid) = true := by
  simp only [entries1,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,Bool.true_and]

theorem valid1 (e : Entry) (h : e ∈ entries1) : e.valid :=
  of_decide_eq_true (List.all_eq_true.1 checked e h)

end Seven.GrownWord
