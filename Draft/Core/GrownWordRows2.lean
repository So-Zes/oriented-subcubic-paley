module

public import Draft.Core.GrownWordWitness

@[expose] public section

/-!
# Enlarged-square witnesses for square words, group 3 of 4

The seven assignments in a row handle the long state and the six
possible source pairs of an alternating square.
-/

namespace Seven.GrownWord

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨129,2,1,false,false,0x166546c0ce205861cca80d8732a8122169420899a28901dca1001⟩
private theorem c0 : decide r0.valid = true := by decide +kernel
private def r1 : Entry := ⟨129,2,1,false,true,0x14a586c059929862a6700d8ce2081233881208c0ccc9033171001⟩
private theorem c1 : decide r1.valid = true := by decide +kernel
private def r2 : Entry := ⟨129,2,1,true,false,0x13a616c0c0c95861d4410d872960123089320885a50903054b001⟩
private theorem c2 : decide r2.valid = true := by decide +kernel
private def r3 : Entry := ⟨129,2,1,true,true,0x1ccaaac05292d862a6710d8a99c01230333208c6c60901889d001⟩
private theorem c3 : decide r3.valid = true := by decide +kernel
private def r4 : Entry := ⟨130,1,0,false,false,0x307616c02ae518628cd40d8a844c1201cca2080ae84902a2d4001⟩
private theorem c4 : decide r4.valid = true := by decide +kernel
private def r5 : Entry := ⟨130,1,0,false,true,0x146316c0c6561861d2a80d8766a81221c2a208958c4901c5a1001⟩
private theorem c5 : decide r5.valid = true := by decide +kernel
private def r6 : Entry := ⟨130,1,0,true,false,0x30a8b6c051d8586307610d8a8b5012022d42080ae4c9031113001⟩
private theorem c6 : decide r6.valid = true := by decide +kernel
private def r7 : Entry := ⟨130,1,0,true,true,0x140736c0518c5861d9aa0d8cd4601202358208cd474902a073001⟩
private theorem c7 : decide r7.valid = true := by decide +kernel
private def r8 : Entry := ⟨130,2,3,false,false,0x1d8446c0a8105862e8540d89aa281226aaa2082d4a8901d2a1001⟩
private theorem c8 : decide r8.valid = true := by decide +kernel
private def r9 : Entry := ⟨130,2,3,false,true,0x2e8546c0a81c586140580d89aaa81233501208ba10890252b1001⟩
private theorem c9 : decide r9.valid = true := by decide +kernel
private def r10 : Entry := ⟨130,2,3,true,false,0x1d8416c05a195861d8610d8b94501228713208ba150902528b001⟩
private theorem c10 : decide r10.valid = true := by decide +kernel
private def r11 : Entry := ⟨130,2,3,true,true,0x252b16c0c2a2d862a0710d835c7012287332087611090252b3001⟩
private theorem c11 : decide r11.valid = true := by decide +kernel
private def r12 : Entry := ⟨141,0,1,false,false,0xcca16c0ca305862cca10d8d43a81222654208172849034aca001⟩
private theorem c12 : decide r12.valid = true := by decide +kernel
private def r13 : Entry := ⟨141,0,1,false,true,0x150f16c046b2986350f10d8ae20412328c1208d43c4901ad2a001⟩
private theorem c13 : decide r13.valid = true := by decide +kernel
private def r14 : Entry := ⟨141,0,1,true,false,0x3540b6c0d0895862c2250d86a04c1232813208d502c9032654001⟩
private theorem c14 : decide r14.valid = true := by decide +kernel
private def r15 : Entry := ⟨141,0,1,true,true,0x342336c046c2d863540b0d81729612342332088c5cc9034a58001⟩
private theorem c15 : decide r15.valid = true := by decide +kernel
private def r16 : Entry := ⟨142,1,0,false,false,0x87616c0c8b5186352d40d86844c1222b932088d684902c62a001⟩
private theorem c16 : decide r16.valid = true := by decide +kernel
private def r17 : Entry := ⟨142,1,0,false,true,0x346316c0466a1862c5a80d8d58a8123462a208d58c4902c5a1001⟩
private theorem c17 : decide r17.valid = true := by decide +kernel
private def r18 : Entry := ⟨142,1,0,true,false,0xc08b6c031d85862c5a10d8c8b5012322d42088ae4c9019113001⟩
private theorem c18 : decide r18.valid = true := by decide +kernel
private def r19 : Entry := ⟨142,1,0,true,true,0x340736c0d18c5862c6310d868d601222358208ca8cc901aa33001⟩
private theorem c19 : decide r19.valid = true := by decide +kernel
private def r20 : Entry := ⟨142,3,2,false,false,0x1e5286c01a15186220410d822aa8120350a2081a1a890052a1001⟩
private theorem c20 : decide r20.valid = true := by decide +kernel
private def r21 : Entry := ⟨142,3,2,false,true,0x2b2b06c0d0161860584a0d81aa841208aaa2087949490032b1001⟩
private theorem c21 : decide r21.valid = true := by decide +kernel
private def r22 : Entry := ⟨142,3,2,true,false,0x58616c016185860eaa50d83aa4c1206a94208d616090322cb001⟩
private theorem c22 : decide r22.valid = true := by decide +kernel
private def r23 : Entry := ⟨142,3,2,true,true,0x32b16c01a1a9863204b0d822acc121e528208acac0900c4dd001⟩
private theorem c23 : decide r23.valid = true := by decide +kernel
private def r24 : Entry := ⟨145,0,3,false,false,0x283016c0c6c05861d1a10d809e84122142a208350a8902140a001⟩
private theorem c24 : decide r24.valid = true := by decide +kernel
private def r25 : Entry := ⟨145,0,3,false,true,0x142316c02a051861ca6a0d8950c41231b012084e084902142a001⟩
private theorem c25 : decide r25.valid = true := by decide +kernel
private def r26 : Entry := ⟨145,0,3,true,false,0x184656c052995863088b0d809e2c122a65320875195100a814001⟩
private theorem c26 : decide r26.valid = true := by decide +kernel
private def r27 : Entry := ⟨145,0,3,true,true,0x3088b6c0529cd8614a730d8a99cc122a673208751949031558001⟩
private theorem c27 : decide r27.valid = true := by decide +kernel
private def r28 : Entry := ⟨146,2,3,false,false,0x1c5a86c07660586019540d81132812264ea208993a8901d9a1001⟩
private theorem c28 : decide r28.valid = true := by decide +kernel
private def r29 : Entry := ⟨146,2,3,false,true,0x2a2f06c00655186319580d8993a81202ba1208b9308900b52a001⟩
private theorem c29 : decide r29.valid = true := by decide +kernel
private def r30 : Entry := ⟨146,2,3,true,false,0x2a2c16c05a595861d9a10d8b935012044d3208c6560900458b001⟩
private theorem c30 : decide r30.valid = true := by decide +kernel
private def r31 : Entry := ⟨146,2,3,true,true,0x2a2f16c03664d8618bae0d851d601214773208a8bc0900b52e001⟩
private theorem c31 : decide r31.valid = true := by decide +kernel
private def r32 : Entry := ⟨151,1,0,false,false,0xc4216c047551862c0e50d8af4281232b0b2088d084902c66a001⟩
private theorem c32 : decide r32.valid = true := by decide +kernel
private def r33 : Entry := ⟨151,1,0,false,true,0x346b16c0c8ca1862c4580d8af4a81232b33208d5ac49034541001⟩
private theorem c33 : decide r33.valid = true := by decide +kernel
private def r34 : Entry := ⟨151,1,0,true,false,0x1580b6c03108586346a10d86a9501222214208cac2c901aa53001⟩
private theorem c34 : decide r34.valid = true := by decide +kernel
private def r35 : Entry := ⟨151,1,0,true,true,0x358b36c0d1ac586346b10d8ad1601232328208d62cc90198b3001⟩
private theorem c35 : decide r35.valid = true := by decide +kernel
private def r36 : Entry := ⟨152,2,3,false,false,0x1c3686c0aa60586189650d899d28122676a20870da8901d521001⟩
private theorem c36 : decide r36.valid = true := by decide +kernel
private def r37 : Entry := ⟨152,2,3,false,true,0x142f06c0aa6c5860a9580d899da81213ba120870d0890255b1001⟩
private theorem c37 : decide r37.valid = true := by decide +kernel
private def r38 : Entry := ⟨152,2,3,true,false,0x2a9816c06259586139a10d835350120d4d320850b60902558b001⟩
private theorem c38 : decide r38.valid = true := by decide +kernel
private def r39 : Entry := ⟨152,2,3,true,true,0x255b16c0a264d862a9b10d8c536012285b320850bc090285b3001⟩
private theorem c39 : decide r39.valid = true := by decide +kernel
private def r40 : Entry := ⟨155,1,2,false,false,0xaac16c05ab51862a3a80d8635a8122578a208c2b70902e421001⟩
private theorem c40 : decide r40.valid = true := by decide +kernel
private def r41 : Entry := ⟨155,1,2,false,true,0x30af16c03636186318f00d8c630812310f3208995849033431001⟩
private theorem c41 : decide r41.valid = true := by decide +kernel
private def r42 : Entry := ⟨155,1,2,true,false,0x310e56c05ab85861c5410d87156012310e6208283b9101d80b001⟩
private theorem c42 : decide r42.valid = true := by decide +kernel
private def r43 : Entry := ⟨155,1,2,true,true,0xa0cb6c0c2bc58630af10d8c63c01225398208c43cc9031833001⟩
private theorem c43 : decide r43.valid = true := by decide +kernel
private def r44 : Entry := ⟨157,1,0,false,false,0x354216c0d0851862c2140d86a028123280a208d5084903266a001⟩
private theorem c44 : decide r44.valid = true := by decide +kernel
private def r45 : Entry := ⟨157,1,0,false,true,0x85716c0ca3a186354580d8c99a8122266a2080ecc49034ac1001⟩
private theorem c45 : decide r45.valid = true := by decide +kernel
private def r46 : Entry := ⟨157,1,0,true,false,0x1518b6c046b8586354210d86b5501234214208ca02c901a813001⟩
private theorem c46 : decide r46.valid = true := by decide +kernel
private def r47 : Entry := ⟨157,1,0,true,true,0x88b36c046cc586350ee0d8d516012328e82080e2cc9019b33001⟩
private theorem c47 : decide r47.valid = true := by decide +kernel
private def r48 : Entry := ⟨177,0,3,false,false,0x1ca426c0ab40586142210d84e084120a82a20809e851002d4a001⟩
private theorem c48 : decide r48.valid = true := by decide +kernel
private def r49 : Entry := ⟨177,0,3,false,true,0x4d4a6c0508c586142310d84e0c4122ad01208cec04901ca6a001⟩
private theorem c49 : decide r49.valid = true := by decide +kernel
private def r50 : Entry := ⟨177,0,3,true,false,0x14a656c0732998625c8b0d8ce22c120ad1d208a994c9001ad4001⟩
private theorem c50 : decide r50.valid = true := by decide +kernel
private def r51 : Entry := ⟨177,0,3,true,true,0x25c8b6c010e2d86284730d8972cc12028e5208a99cc9014d58001⟩
private theorem c51 : decide r51.valid = true := by decide +kernel
private def r52 : Entry := ⟨183,0,1,false,false,0xc4216c0cac05862c6420d8548aa122222a2088d084903214a001⟩
private theorem c52 : decide r52.valid = true := by decide +kernel
private def r53 : Entry := ⟨183,0,1,false,true,0xc4316c0310c5863414a0d8cac041232b012088d0c4902c66a001⟩
private theorem c53 : decide r53.valid = true := by decide +kernel
private def r54 : Entry := ⟨183,0,1,true,false,0x3588b6c0d1a99862c4650d86a94c123231d208d622c90290d4001⟩
private theorem c54 : decide r54.valid = true := by decide +kernel
private def r55 : Entry := ⟨183,0,1,true,true,0x10a736c03062d863588b0d8ad1cc12220e5208d62cc9034558001⟩
private theorem c55 : decide r55.valid = true := by decide +kernel
private def r56 : Entry := ⟨184,1,0,false,false,0xd0a16c0c5851862898d0d8ce8281231a0a208ce8289031614001⟩
private theorem c56 : decide r56.valid = true := by decide +kernel
private def r57 : Entry := ⟨184,1,0,false,true,0xd0b16c052e61862859c0d8cc1a812042b3208cc1a8902a981001⟩
private theorem c57 : decide r57.valid = true := by decide +kernel
private def r58 : Entry := ⟨184,1,0,true,false,0x302e56c02b385861cc210d8a985012316142089562c902ac13001⟩
private theorem c58 : decide r58.valid = true := by decide +kernel
private def r59 : Entry := ⟨184,1,0,true,true,0x3085d6c02a5c5861d1310d8cc1701202c582080a174901c373001⟩
private theorem c59 : decide r59.valid = true := by decide +kernel
private def r60 : Entry := ⟨184,2,3,false,false,0xace86c070d09860d4d40d83734c120b96a20899da8901dc21001⟩
private theorem c60 : decide r60.valid = true := by decide +kernel
private def r61 : Entry := ⟨184,2,3,false,true,0x14cf06c0956c586142d80d82e5a8122a981208533cc902a631001⟩
private theorem c61 : decide r61.valid = true := by decide +kernel
private def r62 : Entry := ⟨184,2,3,true,false,0x13ba16c058b95862634a0d837350120dcd32082b360900270d001⟩
private theorem c62 : decide r62.valid = true := by decide +kernel
private def r63 : Entry := ⟨184,2,3,true,true,0x13bb16c0c0b2d86255b10d82b3601214cf3208533c09014bb3001⟩
private theorem c63 : decide r63.valid = true := by decide +kernel
private def r64 : Entry := ⟨190,1,0,false,false,0xc0a16c0d1851862c6140d86a8281232a0a208ca828903206a001⟩
private theorem c64 : decide r64.valid = true := by decide +kernel
private def r65 : Entry := ⟨190,1,0,false,true,0xc0b16c0473a1863405c0d8c81a8122206a208881a89019941001⟩
private theorem c65 : decide r65.valid = true := by decide +kernel
private def r66 : Entry := ⟨190,1,0,true,false,0x3460d6c030285862c0a10d8d585012346142080d42c9019c13001⟩
private theorem c66 : decide r66.valid = true := by decide +kernel
private def r67 : Entry := ⟨190,1,0,true,true,0x3585d6c0302c5862c0b10d8c81701222b982080cacc901a373001⟩
private theorem c67 : decide r67.valid = true := by decide +kernel
private def r68 : Entry := ⟨190,3,2,false,false,0x11cc46c068d3586322c10d8233a8121598b208233a89035621001⟩
private theorem c68 : decide r68.valid = true := by decide +kernel
private def r69 : Entry := ⟨190,3,2,false,true,0x22b8d6c0d4b6186233710d8a66081208cea20831d089020bb1001⟩
private theorem c69 : decide r69.valid = true := by decide +kernel
private def r70 : Entry := ⟨190,3,2,true,false,0x22b816c0d4b85860e4e50d83a54c121e95420843370903560b001⟩
private theorem c70 : decide r70.valid = true := by decide +kernel
private def r71 : Entry := ⟨190,3,2,true,true,0x207716c08cdc586322cb0d8233cc121e968208473109010733001⟩
private theorem c71 : decide r71.valid = true := by decide +kernel
private def r72 : Entry := ⟨193,1,2,false,false,0x166416c0c0c5186338a80d8c5aa8122668a20885aa89030561001⟩
private theorem c72 : decide r72.valid = true := by decide +kernel
private def r73 : Entry := ⟨193,1,2,false,true,0x14a716c0ce2a1861d4700d8b990812216aa20899a0490316aa001⟩
private theorem c73 : decide r73.valid = true := by decide +kernel
private def r74 : Entry := ⟨193,1,2,true,false,0xad256c04e985861d4410d8b8c601225c94208c224c901888b001⟩
private theorem c74 : decide r74.valid = true := by decide +kernel
private def r75 : Entry := ⟨193,1,2,true,true,0x14a4b6c0529c5861d4710d8751c012338a8208c0c98902a8f3001⟩
private theorem c75 : decide r75.valid = true := by decide +kernel
private def r76 : Entry := ⟨196,1,2,false,false,0x355016c057151862b8680d8ae1a81234a8b20880a509032761001⟩
private theorem c76 : decide r76.valid = true := by decide +kernel
private def r77 : Entry := ⟨196,1,2,false,true,0x34ab16c0d0aa1861a8700d8ae10812350b32088ea049034ab1001⟩
private theorem c77 : decide r77.valid = true := by decide +kernel
private def r78 : Entry := ⟨196,1,2,true,false,0x85256c02148586355010d86a1601220294208d424c901e08b001⟩
private theorem c78 : decide r78.valid = true := by decide +kernel
private def r79 : Entry := ⟨196,1,2,true,true,0x1084b6c0d2ac58634ab10d86a1c012342a8208d42cc90350b3001⟩
private theorem c79 : decide r79.valid = true := by decide +kernel
private def r80 : Entry := ⟨200,1,0,false,false,0xa7616c058b51862e08d0d862528122674a20899d84902e62a001⟩
private theorem c80 : decide r80.valid = true := by decide +kernel
private def r81 : Entry := ⟨200,1,0,false,true,0x316316c02e561862e2a80d8b98a81233a33208c13c4901d501001⟩
private theorem c81 : decide r81.valid = true := by decide +kernel
private def r82 : Entry := ⟨200,1,0,true,false,0xa94b6c04ee8586162d68d8c0b50123306620812a2c901d113001⟩
private theorem c82 : decide r82.valid = true := by decide +kernel
private def r83 : Entry := ⟨200,1,0,true,true,0x31a336c0ce8c586316310d8614601226358208981cc9033a33001⟩
private theorem c83 : decide r83.valid = true := by decide +kernel
private def r84 : Entry := ⟨203,0,3,false,false,0x2e8816c0ba20586018a10d811a8412257aa20811150902538a001⟩
private theorem c84 : decide r84.valid = true := by decide +kernel
private def r85 : Entry := ⟨203,0,3,false,true,0x2e8b16c0ba2c5862e8b10d8a1ac41216ae1208ba204900d8ea001⟩
private theorem c85 : decide r85.valid = true := by decide +kernel
private def r86 : Entry := ⟨203,0,3,true,false,0x18a56c076095863180b0d89952c122e413208b904c900b554001⟩
private theorem c86 : decide r86.valid = true := by decide +kernel
private def r87 : Entry := ⟨203,0,3,true,true,0x3180b6c0ba04d862e8330d8b90cc122e433208b90cc9033458001⟩
private theorem c87 : decide r87.valid = true := by decide +kernel
private def r88 : Entry := ⟨205,0,1,false,false,0x11ae16c0543a986328c10d8d297012350ea208d2b84903540b001⟩
private theorem c88 : decide r88.valid = true := by decide +kernel
private def r89 : Entry := ⟨205,0,1,false,true,0xe6b16c039ac586296b10d8b3284120388120819ac490350ea001⟩
private theorem c89 : decide r89.valid = true := by decide +kernel
private def r90 : Entry := ⟨205,0,1,true,false,0x11b0b6c0d50b9861e2250d81995a1205d132088152c902b816001⟩
private theorem c90 : decide r90.valid = true := by decide +kernel
private def r91 : Entry := ⟨205,0,1,true,true,0xe1736c0d502d861940b0d8b08cc1206333208d08cc902b898001⟩
private theorem c91 : decide r91.valid = true := by decide +kernel
private def r92 : Entry := ⟨206,0,3,false,false,0x322c16c07a5058606aa10d81aa84120e4ea208313a890352ca001⟩
private theorem c92 : decide r92.valid = true := by decide +kernel
private def r93 : Entry := ⟨206,0,3,false,true,0x223716c01615186290b10d881dc41206aa1208d1304900e4ea001⟩
private theorem c93 : decide r93.valid = true := by decide +kernel
private def r94 : Entry := ⟨206,0,3,true,false,0x119a56c07a8958632a0b0d8d182c12035132081944c9005854001⟩
private theorem c94 : decide r94.valid = true := by decide +kernel
private def r95 : Entry := ⟨206,0,3,true,true,0x650b6c03a54d86111330d8b18cc12157332081a1989035858001⟩
private theorem c95 : decide r95.valid = true := by decide +kernel

def entries2 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked :
    (entries2.all fun e => decide e.valid) = true := by
  simp only [entries2,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,Bool.true_and]

theorem valid2 (e : Entry) (h : e ∈ entries2) : e.valid :=
  of_decide_eq_true (List.all_eq_true.1 checked e h)

end Seven.GrownWord
