module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 2. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨18,3,2,false,false,23,[]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨18,3,2,false,true,11,[0x6328408,0x2d2d092]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨18,3,2,true,false,23,[]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨18,3,2,true,true,0,[0x38b043e,0x571646,0x2d2d071,0x54582e5,0x89a71f,0x459749]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨20,0,1,false,false,9,[0x2b84216,0x1cc1429,0x234422f,0x3c0d441,0x3374292,0x353032e]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨20,0,1,false,true,6,[0x5626208,0x10a0258,0x2108478,0x7302f3,0x358d40d,0x2b85416,0x3c0d424,0x474432f,0x3353830,0x6aa0248,0x47414a3,0x6a2621a,0x52a0234,0x4744238,0x10a0254,0x52a0265,0x52a027f,0x10a028b,0x10a0292,0x22c62c2,0x6aa02db,0x4744352]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨20,0,1,true,false,23,[]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨20,0,1,true,true,19,[0xab166f,0x335168d,0x10a5c30,0x560e642,0x6a16648,0x560e60a,0x475169c,0x2a0e60c,0x560e60f,0x3c0e624,0x6856633,0x598ca34,0x358ca37,0xc5ca50,0x570a6d6,0x3c0bae2,0x2b8a6e5,0x11326eb,0x113274d,0x3c0e614,0x2a0e616,0x2a0e646,0x461665b,0xab1714,0x3351717,0x10b1723,0x350a728,0x732739]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨20,2,3,false,false,23,[]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨20,2,3,false,true,15,[0x64ec236,0x197043a,0xa9e640,0x529b054,0x22ed05d,0x19704ba,0x19704cd,0xb9e6d3,0x64ec327,0xc5d52d,0x64ec348,0x585b154,0x1970433,0xa9e63f,0x409a642,0x409a643,0x5859532,0xc5d533,0x22e893c,0x64ec351,0x64ec232,0xced438,0x22edc4f,0x529b058,0x5999673,0x3536078,0x22ed079,0x459b07b,0x585b0ee,0x64ec32b,0x22e8935,0x585b149]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨20,2,3,true,false,20,[0x22ed06c,0xced478,0x5859430,0x22ed042,0x64ec248,0x459b06f,0xced48d,0x686d00a,0x353609c,0x585b009,0x32b600c,0x585b00f,0x405a624,0x409ba37,0x32b285b,0x652d0a2,0x652cabf,0x686d0d6,0x585b0e2,0x585b014,0x64eca34,0x64ec246,0x405a747,0x64ec34b]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨20,2,3,true,true,15,[0x409ba36,0x22ed03a,0x32b6040,0xa9e254,0x197045d,0x33728ba,0x686d0cd,0x33760d3,0x64ecb27,0x585b12d,0x686d148,0x22e8954,0x22edc33,0x529b03f,0x32b6042,0x529b043,0x585b132,0x686d133,0x64ec33c,0x22e8951,0xa9e632,0x529b038,0x22ed04f,0x409a658,0x3536073,0x4598278,0x4598279,0x459827b,0xc5d4ee,0x585972b,0x64ec335,0xc5b949]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨27,1,2,false,false,23,[]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨27,1,2,false,true,2,[0x43a8438,0x28f02e5]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨27,1,2,true,false,23,[]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨27,1,2,true,true,10,[0x422e60a,0x1419629,0x281a62f,0x4cad041,0x1558315,0x28f052e]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨29,1,0,false,false,11,[0x3501408,0x3361692]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨29,1,0,false,true,23,[]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨29,1,0,true,false,23,[]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨29,1,0,true,true,23,[]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨29,2,3,false,false,23,[]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨29,2,3,false,true,22,[0x651d030,0x587140a]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨29,2,3,true,false,23,[]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨29,2,3,true,true,23,[]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨36,0,3,false,false,23,[]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨36,0,3,false,true,18,[0x3356350,0xb9e246]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨36,0,3,true,false,23,[]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨36,0,3,true,true,9,[0x1946616,0x44c2629,0x22c162f,0x5621641,0x4742692,0x72e72e]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨39,2,3,false,false,23,[]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨39,2,3,false,true,11,[0x4790408,0x6465092]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨39,2,3,true,false,23,[]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨39,2,3,true,true,1,[0x331283e,0x354e071,0x588b09a,0x68d551f,0x354e349,0x1d60552]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨40,0,1,false,false,11,[0x2621408,0x1614292]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨40,0,1,false,true,23,[]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨40,0,1,true,false,23,[]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨40,0,1,true,true,23,[]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨40,3,2,false,false,23,[]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨40,3,2,false,true,22,[0x2ce5030,0x175600a]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨40,3,2,true,false,23,[]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨40,3,2,true,true,23,[]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨43,1,0,false,false,9,[0x382c216,0x142c229,0x621942f,0x3829441,0x391692,0x543432e]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨43,1,0,false,true,6,[0x3b06208,0x5445458,0x3a46678,0x63062f3,0x3b0620d,0x3b06216,0x5d06224,0x4af512f,0x16ab830,0x3a45448,0x4d4e0a3,0x281e21a,0x5445434,0x2675438,0x4c8e654,0x5446665,0x3a4667f,0x142b88b,0x16ab892,0x3a30c2,0x3b062db,0x3163152]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨43,1,0,true,false,23,[]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨43,1,0,true,true,12,[0x281e294,0x141e29a,0x315c30,0x3b06317,0x6306323,0x6646609,0x544660a,0x664660c,0x3a46616,0x5446624,0x316305a,0x6306298,0x141e2b6,0x2d630e5,0x3a30f3,0x3a45533,0x5c83937,0x388393a,0x142b94f,0x664662c,0x3163047,0x3a305e,0x56306f,0x316308b,0x316308d,0x8d50de,0x2835535,0x6645555]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨43,3,2,false,false,23,[]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨43,3,2,false,true,15,[0x1b13036,0x31663a,0x31a5440,0x5d14254,0x5d1265d,0x3a642ba,0x50d66cd,0x66894d3,0x4c8d527,0x5d1432d,0x1b13148,0x5d14354,0x316633,0x31a543f,0x27a1a42,0x27a1a43,0x314d32,0x5d14333,0x668953c,0x4c8d551,0x31a5432,0x5d14238,0x5d1264f,0x5d14258,0x4d4d073,0x3a61478,0x549679,0x266627b,0x4c8d4ee,0x1b1312b,0x6689535,0x5d14349]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨43,3,2,true,false,14,[0x668a894,0x88a69a,0x4ac9430,0x4ac9517,0x4acb123,0x4acb009,0x60cd40a,0x4acb00f,0x668a8ed,0x8ca60c,0x1796024,0x1b13860,0x3a64298,0x88a6b6,0x4c8d4df,0x60cd502,0x4acb120,0x668a94f,0x549755,0x60cb814,0x31a544c,0x549691,0x50d62e5,0x50d62ea,0x88a6eb,0x1b1312f]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨43,3,2,true,true,15,[0x5196236,0x179603a,0x31a5c40,0x27a1a54,0x5d1425d,0x66894ba,0x50d62cd,0x4c8d0d3,0x1b13127,0x31672d,0x668a948,0x4c8d154,0x1b13033,0x27a1a3f,0x31a5442,0x31a5443,0x5d14332,0x314b33,0x668a93c,0x4c8d151,0x1b13032,0x316638,0x1b1304f,0x1b13058,0x3a61473,0x2666078,0x2666079,0x266607b,0x88a6ee,0x316632b,0x4c8d135,0x549749]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows1 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked1 : (rows1.all Row.checked)=true := by
  simp only [rows1,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
