module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 4. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨98,0,1,false,false,15,[0x266a836,0x60e543a,0x50e5440,0x280a854,0x4a5d45d,0x62142ba,0x31562cd,0x31562d3,0x3b31527,0x4d5032d,0x3150348,0x1ae0554,0x4a5d433,0x4a5d43f,0x4a5d442,0x50e5443,0x6150332,0x3150333,0x542153c,0x28e8351,0x3b35432,0x280a838,0x60e544f,0x666a858,0x4214273,0x5c9c278,0x4214279,0x621427b,0x14214ee,0x278892b,0x3150335,0x4398349]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨98,0,1,false,true,23,[]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨98,0,1,true,false,15,[0x2d42636,0x4d4263a,0x3a53a40,0x266a654,0x3a53a5d,0x6214aba,0x4d466cd,0x3b31ad3,0x2781727,0x2d2972d,0x1781748,0x1421754,0x4d42633,0x4383a3f,0x4383a42,0x6222643,0x2d29732,0x3811b33,0x542173c,0x5421751,0x2d42632,0x2d42638,0x666a64f,0x6222658,0x32e673,0x2d46678,0x4d46679,0x154667b,0x14216ee,0x278172b,0x3b31b35,0x4381749]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨98,0,1,true,true,7,[0x2d46632,0x62226eb]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨100,0,3,false,false,6,[0x598b808,0x72e258,0xc5d478,0xa9e2f3,0x1ce040d,0x64e5416,0x775424,0x695432f,0x4598230,0x652c248,0x529c2a3,0x459821a,0x4610234,0x599c238,0x599c254,0x4610265,0x77547f,0x461028b,0x1970492,0x45982c2,0x529c2db,0x6954352]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨100,0,3,false,true,17,[0x6a14236,0x212823a,0x2128240,0x6a14245,0x72e254,0x459825d,0x40982cd,0x40982d3,0x4750327,0x652c348,0x1970554,0x4610233,0xb9e23f,0x4610258,0x686a8ba,0x6854302,0x6854320,0x6954332,0x529c33c,0x4610232,0x3c16238,0xb9e242,0x652c252,0x3356273,0x3c16278,0x1c20479,0x1c2047b,0x358a8b5,0x45982c1,0x3c162ce,0x3c562fc,0x570b92b,0x4098335,0x3356349]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨100,0,3,true,false,10,[0x1cc4a0a,0x22c1629,0x44c262f,0x6a14a41,0x2069715,0x409ad2e]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨100,0,3,true,true,22,[0x44c2630,0x1cc660a]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨103,3,2,false,false,7,[0x3d11432,0x56882eb]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨103,3,2,false,true,23,[]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨103,3,2,true,false,16,[0x57a4236,0x53a3840,0x53a3845,0x4192654,0x3d1025d,0x3c884c1,0x6b12927,0x6563b2d,0x6b12932,0x3c89548,0x568894a,0x57a4233,0x11a4c3f,0x214c273,0x3d49482,0x588e2b4,0x68d5502,0x6ad0920,0x1d63154,0x6b12832,0x4192638,0x4795048,0x4191652,0x1162c6c,0x3d48279,0x354e281,0x3c894b5,0x3c894ca,0x568c32b,0x1d6312f,0x3315530,0x1d63135,0x3c8853f,0x588e749]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨103,3,2,true,true,15,[0x53a3836,0x3d1023a,0x4795040,0x4191654,0x479505d,0x3c894ba,0x2ace0cd,0x56888d3,0x1d63127,0x588e72d,0x3c88548,0x3315554,0x4795033,0x419163f,0x3d10242,0x4795043,0x5688332,0x3c88533,0x6b1293c,0x6b12951,0x4795032,0x11a4c38,0x3d1024f,0x3d11458,0x3d48273,0x6a62878,0x354e279,0x3d4947b,0x40d26ee,0x588e32b,0x5688935,0x5889749]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨104,0,1,false,false,21,[0x175032c,0x4a0a834]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨104,0,1,false,true,23,[]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨104,0,1,true,false,20,[0x5053a6c,0x5583a78,0x3981630,0x5053a42,0x6342648,0x394666f,0x394668d,0x4c6a60a,0x4c0cc9c,0x3981609,0x2c2160c,0x3b8160f,0x3981624,0x3a22637,0x4ab3a5b,0x50b4aa2,0x4ab4abf,0x63466d6,0x31296e2,0x3b81614,0x4c6a634,0x2c22646,0x2621747,0x398174b]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨104,0,1,true,true,12,[0x3b81694,0x2c2169a,0x3946630,0x3129717,0x5581723,0x3946609,0x5053a0a,0x853a0c,0x5583a16,0x3946624,0x394665a,0x2621698,0x26216b6,0x67426e5,0x853af3,0x3942733,0x50b4b37,0x3a2273a,0x394274f,0x394662c,0x54c4a47,0x54c4a5e,0x398166f,0x398168b,0x558168d,0x63426de,0x3a22735,0x285ad55]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨109,3,2,false,false,12,[0x4089494,0x6a8a89a,0x44cb030,0x44ce117,0x5710323,0x52d2609,0x44cb00a,0x44cb00c,0x4748416,0x4748424,0x199605a,0x4089498,0x3c602b6,0x44ce0e5,0x44cb0f3,0x2363133,0x2363137,0x236313a,0x571034f,0xcc962c,0x714a47,0x571085e,0x236306f,0x3c6028b,0x474848d,0x6a884de,0xa8e735,0x2363155]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨109,3,2,false,true,23,[]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨109,3,2,true,false,19,[0x474d46f,0x236308d,0x4748430,0x5714242,0x1995048,0x474d40a,0x199509c,0x52d260c,0x44cb00f,0x44ce024,0x5714233,0x5714234,0x1112837,0x5996250,0x44cb0d6,0x44ce0e2,0x40896e5,0x44ce0eb,0x6a8854d,0x64cb814,0x474d016,0x714a46,0x599165b,0x3c61514,0x3c61517,0x44cb123,0x5714328,0x5714339]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨109,3,2,true,true,21,[0x474d52c,0x5996234]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨110,1,2,false,false,11,[0x5215408,0xca1692]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨110,1,2,false,true,16,[0x680d436,0x5650440,0x650445,0x1811454,0x680d45d,0x52128c1,0x2ae6127,0x2ae612d,0xae6132,0xd53148,0x342434a,0x680d433,0x1d5043f,0x4189673,0x5212882,0xd530b4,0xae6102,0x5215520,0x640c354,0x5215432,0x1d50438,0x6809448,0x650452,0xa5666c,0x4189679,0x418a681,0xd530b5,0xb0e2ca,0xd5312b,0x6b0832f,0xae6130,0x3ca1735,0x640e33f,0x1d53149]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨110,1,2,true,false,9,[0x5654a16,0xa52629,0xca162f,0x440b841,0xd53092,0x521552e]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨110,1,2,true,true,19,[0xae606f,0x342428d,0xa52630,0x78d042,0x3222848,0xa5660a,0x6b0829c,0xa5660c,0x3ca160f,0x3ca1624,0x478d033,0xd53034,0xd53037,0xd53050,0x56504d6,0x418a6e2,0xd530e5,0x1d530eb,0x680954d,0xca1614,0x3ca1616,0x2ae6046,0x478d05b,0xb08314,0xb08317,0x640c323,0x680d528,0x650539]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨113,0,1,false,false,16,[0x2c45436,0x3b93840,0x35a845,0x2845454,0x4a1a85d,0x15a02c1,0x2cc8527,0x2cc852d,0x2cc8532,0x1760348,0x274854a,0x4c45433,0x4a1a83f,0x4284273,0x1634282,0x67602b4,0x3948502,0x55a0320,0x15a0354,0x2c45432,0x2845438,0x4c45448,0x2705452,0x4c4386c,0x4284279,0x4f4281,0x17602b5,0x1a862ca,0x676032b,0x394852f,0x5cc8530,0x3b90935,0x636033f,0x1760349]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨113,0,1,false,true,19,[0x394846f,0x55a028d,0x1a86230,0x2f0242,0x6360248,0x4c4540a,0x4c4289c,0x284540c,0x3b9380f,0x2706224,0x6760233,0x4a84234,0x1760237,0x55a0250,0x63602d6,0x67602e2,0x67602e5,0x63602eb,0x163434d,0x1a86214,0x2c45416,0x15a0246,0x15a025b,0x4f4314,0x1634317,0x1a84323,0x4a84328,0x2f4339]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨113,0,1,true,false,12,[0x3a8ca94,0x2ccca9a,0x3991630,0x1632717,0x1a32723,0x3111609,0x87260a,0x611160c,0x5c19a16,0x3991624,0x394a65a,0x2ccca98,0x42d4cb6,0x61116e5,0x294e6f3,0x3111733,0x4b91737,0x311173a,0x399174f,0x399162c,0x5c63a47,0x87265e,0x308e66f,0x394e68b,0x3a8e68d,0x519ade,0x3111735,0x519b55]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨113,0,1,true,true,23,[]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨113,2,3,false,false,12,[0x60ad494,0x307149a,0x29a8230,0x3871b17,0x3076323,0x35e609,0x435840a,0x435840c,0x5ab816,0x35d424,0x4a1b05a,0x29a8298,0x30714b6,0x4c182e5,0x16360f3,0x4358533,0x551cd37,0x551973a,0x435854f,0x95e22c,0x4a1b047,0x262d05e,0x4a1846f,0x4a1b08b,0x4a1b08d,0x16360de,0x435a735,0x95e355]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨113,2,3,false,true,13,[0x29a8294,0x60ad49a,0x435a630,0x4358409,0x435a60a,0x35e60f,0x262d0ed,0x2f5502,0x511c320,0x29a9a0c,0x4358424,0x4a1b060,0x4a1b091,0x60ac298,0x60ad4b6,0x262d0df,0x435a73a,0x35d54f,0x5519752,0x511c355,0x435a614,0x262d04c,0x262d08b,0x4a1b0de,0x16360ea,0x3072909,0x5519721]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨113,2,3,true,false,23,[]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨113,2,3,true,true,9,[0x29a8216,0x435a629,0x5ab82f,0x262d041,0x35d492,0x551cd2e]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨114,1,0,false,false,0,[0x317143e,0x1541446,0x318a671,0x27842e5,0x154151f,0x4384349]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨114,1,0,false,true,22,[0x3816230,0x8b380a]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨114,1,0,true,false,23,[]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨114,1,0,true,true,23,[]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨125,0,1,false,false,23,[]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨125,0,1,false,true,22,[0x3506230,0x584540a]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨125,0,1,true,false,23,[]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨125,0,1,true,true,23,[]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨125,3,2,false,false,23,[]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨125,3,2,false,true,23,[]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨125,3,2,true,false,23,[]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨125,3,2,true,true,22,[0x695d430,0x35ac20a]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨126,1,2,false,false,9,[0x3d28216,0x1d28229,0x2b3022f,0x645e641,0x1899692,0x239b12e]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨126,1,2,false,true,2,[0x2a58438,0x2b302e5]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨126,1,2,true,false,23,[]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨126,1,2,true,true,23,[]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows3 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked3 : (rows3.all Row.checked)=true := by
  simp only [rows3,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
