module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 5. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨129,2,1,false,false,23,[]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨129,2,1,false,true,2,[0x6710438,0x3a882e5]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨129,2,1,true,false,23,[]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨129,2,1,true,true,10,[0x294b00a,0x54ce229,0x399542f,0x54ce041,0x294b115,0x42d292e]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨130,1,0,false,false,23,[]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨130,1,0,false,true,22,[0x4385430,0x1ac620a]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨130,1,0,true,false,23,[]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨130,1,0,true,true,23,[]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨130,2,3,false,false,22,[0x3b08230,0x5d0840a]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨130,2,3,false,true,23,[]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨130,2,3,true,false,23,[]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨130,2,3,true,true,23,[]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨141,0,1,false,false,23,[]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨141,0,1,false,true,22,[0x52d6230,0x2a1e20a]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨141,0,1,true,false,23,[]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨141,0,1,true,true,1,[0x462e63e,0x761671,0x6a8169a,0x328171f,0x3502749,0x5702752]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨142,1,0,false,false,23,[]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨142,1,0,false,true,12,[0x446b094,0x346b09a,0x5385430,0x2335117,0x6a3123,0x5785409,0x6ac620a,0x354620c,0x68c6216,0x6546224,0x440e65a,0x346b098,0x3ca30b6,0x3d462e5,0x3383af3,0x446b133,0x1d2b137,0x466b13a,0x446b14f,0x538542c,0x68c5447,0x233545e,0x440e66f,0x440e68b,0x466b88d,0x189e2de,0x6a3135,0x466b155]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨142,1,0,true,false,16,[0x4572836,0x680cc40,0x466cc45,0x645a854,0x119a85d,0x21742c1,0x645a927,0x645a92d,0x4572932,0x2399548,0x40e954a,0x18ecc33,0x680cc3f,0x18ec273,0x2399a82,0x33294b4,0x46b4302,0x40ec320,0x2199554,0x645a832,0x645a838,0x119a848,0x3222c52,0x640ca6c,0x10ec279,0x1c99a81,0x23994b5,0x23994ca,0x18e952b,0x78cb2f,0x645a930,0x6899b35,0x219953f,0x3d29549]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨142,1,0,true,true,12,[0x68c6294,0x6ac629a,0x5383a30,0x5383917,0x3383923,0xb0e609,0x654660a,0x354660c,0x680e616,0x6546624,0x446b05a,0x3546298,0x35462b6,0x3ca30e5,0x466b0f3,0x5785533,0x68c5537,0x58c553a,0x446b94f,0x5383a2c,0xa55047,0x233505e,0x446b06f,0x446b08b,0x6a308d,0x189e0de,0x68c5535,0x3385555]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨142,3,2,false,false,9,[0xd0d416,0x5656029,0x6b0b02f,0x1156641,0x6b0b092,0x680a72e]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨142,3,2,false,true,19,[0xb0c26f,0xd0d48d,0x3ca5030,0x3ca5042,0x2ae1648,0x565600a,0x115669c,0x565600c,0xb0940f,0xb09424,0x1156633,0x3ca5034,0x3ca5037,0xd52850,0x4789ad6,0x1d526e2,0x478ace5,0xa542eb,0xa5434d,0x3ca5014,0xb09416,0x6a6246,0xd5425b,0x680b114,0x680b117,0xca4323,0x2226728,0x640d139]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨142,3,2,true,false,23,[]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨142,3,2,true,true,13,[0x680b094,0x115669a,0xd0d430,0x5656009,0xb0c20a,0x3ca500f,0x7894ed,0x5210502,0x640d120,0xb0c20c,0x6b0b024,0xd54260,0xb0c291,0x1156698,0x64096b6,0x7894df,0x521053a,0x65154f,0x640d152,0xa54355,0xb09414,0x6a144c,0xb0948b,0x418e2de,0xa542ea,0x5210509,0x640d121]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨145,0,3,false,false,11,[0x1a85408,0x62d0892]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨145,0,3,false,true,17,[0x2f4236,0x676023a,0x6760240,0x394d445,0x308d454,0x636025d,0x67602cd,0x5c602d3,0x3870327,0x2c44348,0x5060354,0x6360233,0x394d43f,0x3088458,0x31108ba,0x3a34302,0x4286320,0x3a34332,0x506033c,0x6360232,0x4a86238,0x95a842,0x2f4252,0x2706273,0x3110878,0x9a9479,0x311087b,0x3a342b5,0x63602c1,0x55a62ce,0x4a862fc,0x284432b,0x5c60335,0x2c46349]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨145,0,3,true,false,9,[0x508a616,0x6111629,0x508a62f,0x2cce641,0x42d1692,0x54ca72e]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨145,0,3,true,true,12,[0x294e694,0x274e69a,0x508a630,0x1a32717,0x508a723,0x6711609,0x671160a,0x671160c,0x508e616,0x508e624,0x508a65a,0x519a98,0x3115cb6,0x4b916e5,0x359af3,0x54ca733,0x4cd1737,0x5cca73a,0x54ca74f,0x611162c,0x508e647,0x42d165e,0x54ca66f,0x54ca68b,0x42d668d,0x4b916de,0x2cce735,0x42d1755]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨146,2,3,false,false,21,[0x545832c,0x574234]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨146,2,3,false,true,23,[]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨146,2,3,true,false,16,[0x89a636,0x28eb040,0x28eb045,0x574254,0x60eba5d,0x571ac1,0x8ea727,0x266cd2d,0x545e132,0x28eb148,0x8ea74a,0x28ee633,0x57423f,0x439d073,0x439d082,0x1b326b4,0x5c98902,0x4c9d520,0x6669554,0x89a632,0x5c9a838,0x574248,0x28ee052,0x439d06c,0x3b34279,0x439d081,0x632b0b5,0x4a596ca,0x8ea72b,0x28eb12f,0x266cd30,0x28eb135,0x545e33f,0x45c349]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨146,2,3,true,true,15,[0x899636,0x38b503a,0x28ee040,0x28ee654,0x5c9845d,0x3b302ba,0x439d0cd,0x545e0d3,0x4a5e727,0x28eb12d,0x8ea748,0x6668554,0x899633,0x28eb03f,0x28ee042,0x28eb043,0x28eb132,0x266cd33,0x545833c,0x6668551,0x28ee632,0x28eb038,0x38b504f,0x89a658,0x439e073,0x3b30278,0x3b30279,0x3b3027b,0x1573aee,0x4a5972b,0x545e135,0x545e349]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨151,1,0,false,false,15,[0x18f1436,0x57a143a,0x682a640,0x6561654,0x11a145d,0x214a8ba,0x57a1acd,0x46842d3,0x68d4327,0x6ad432d,0x2301748,0x2301754,0x53a1433,0x57a143f,0x1d01442,0x3d4a643,0x4684332,0x4684333,0x40d433c,0x4684351,0x6561632,0x57a1438,0x1d0144f,0x3431658,0x1d01673,0x682a678,0x1161679,0x2b0167b,0x53a1aee,0x188432b,0x4684335,0x6561749]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨151,1,0,false,true,23,[]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨151,1,0,true,false,16,[0x4442836,0x4642840,0x4642845,0x354a854,0x7aa85d,0x23014c1,0x4442927,0x57a152d,0x4442932,0x2301548,0x444294a,0x58cac33,0x3d4a83f,0x1884273,0xd5c282,0x1c842b4,0x4684302,0x4684320,0x2301554,0x4442832,0x354a838,0x58cac48,0x3d4a852,0x6ad426c,0x1884279,0x1c84281,0x23014b5,0x23014ca,0x18f152b,0x57a152f,0x2b01530,0x4642935,0x2b0153f,0x354a949]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨151,1,0,true,true,21,[0x58cd52c,0x6465034]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨152,2,3,false,false,19,[0x4ce946f,0x159b08d,0x285b030,0x6298842,0x629b048,0x386840a,0x513669c,0x386840c,0x1a9a60f,0x285b024,0x2774233,0x2774234,0x4ce9437,0x2774250,0x60596d6,0x27742e2,0x27762e5,0x159d0eb,0x386d14d,0x6059614,0x285b016,0x1a9a846,0x277425b,0x42b5d14,0x6099b17,0x159d123,0x2c5b928,0x285e739]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨152,2,3,false,true,23,[]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨152,2,3,true,false,12,[0x5132694,0x172ac9a,0x3868430,0x629b117,0x6099b23,0x285b009,0x386d00a,0x285e00c,0x386d416,0x1a9a624,0x609965a,0x5132698,0x27342b6,0x285e0e5,0x38684f3,0x285b133,0x386d137,0x285b13a,0x605974f,0x2c5b82c,0x4ced447,0x4ced45e,0x159b06f,0x553028b,0x4ced48d,0x27762de,0x285b135,0x3868555]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨152,2,3,true,true,7,[0x50b6632,0x1b9a6eb]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨155,1,2,false,false,3,[0x1b1945d,0x631e14a,0x28f0230,0x50f5448,0x5431692,0x4a730a2,0x1b1b0fe,0x615b808,0x621e671,0x1b1b09c,0x1b1b0bf,0x38ab0c1,0x28f02df,0x4af14fb,0x4a73135,0x38ab154,0x1b19436,0x1b1944f,0x43a8460,0x382a669,0x38ab0a1,0x631e0b6,0x28f02f4]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨155,1,2,false,true,16,[0x31ad436,0x6318440,0x43a8445,0x5431654,0x50f545d,0x2d1d0c1,0x4a73127,0x631e12d,0x16ae132,0x4a73148,0x4a7314a,0x50f5433,0x631843f,0x1419673,0x281a682,0x1b1b0b4,0x2676102,0x4cad120,0x2d1d154,0x621e632,0x6318438,0x1b19448,0x43a8452,0x621e66c,0x1419679,0x281a681,0x4a730b5,0x50f62ca,0x1b1b12b,0x16ae12f,0x631e130,0x4cad135,0x267613f,0x38ab149]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨155,1,2,true,false,9,[0x621ca16,0x281a629,0x141962f,0x1b1b041,0x4a73092,0x615b92e]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨155,1,2,true,true,22,[0x281a630,0x621e60a]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨157,1,0,false,false,7,[0x6501432,0xcd42eb]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨157,1,0,false,true,23,[]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨157,1,0,true,false,14,[0x695c294,0x6a8429a,0x5701630,0x5284317,0x3284323,0x5701609,0x650160a,0x76160f,0x44f14ed,0x350160c,0x6501624,0x474a860,0x3284298,0x35014b6,0x2ba14df,0x5701702,0x761720,0x44f154f,0x474a955,0x5701614,0x584284c,0x3284291,0x33616e5,0x65014ea,0x35014eb,0x570152f]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨157,1,0,true,true,19,[0x571306f,0x408b08d,0x5716630,0x694b842,0xa8b048,0x6a8ba0a,0x76629c,0x462e60c,0x71660f,0x408ba24,0x5873033,0x651d034,0x5873037,0x6a8b050,0x7130d6,0xa8b0e2,0x3c650e5,0x20730eb,0xccd54d,0x5716614,0x408ba16,0x6a8b046,0x571305b,0x1cd6314,0x52d6317,0x2366323,0x1993928,0x474b939]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows4 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked4 : (rows4.all Row.checked)=true := by
  simp only [rows4,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
