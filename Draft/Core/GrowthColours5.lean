module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 6. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨177,0,3,false,false,9,[0x394d416,0x55a0229,0x636022f,0x2704241,0x5060292,0x1a8552e]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨177,0,3,false,true,18,[0x4286350,0x6113846]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨177,0,3,true,false,23,[]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨177,0,3,true,true,23,[]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨183,0,1,false,false,0,[0x444543e,0x58cd446,0x4684271,0x1c862e5,0x53a031f,0x6560349]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨183,0,1,false,true,22,[0x4686230,0x2b0620a]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨183,0,1,true,false,23,[]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨183,0,1,true,true,23,[]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨184,1,0,false,false,23,[]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨184,1,0,false,true,22,[0x2626230,0x161620a]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨184,1,0,true,false,23,[]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨184,1,0,true,true,23,[]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨184,2,3,false,false,23,[]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨184,2,3,false,true,23,[]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨184,2,3,true,false,23,[]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨184,2,3,true,true,22,[0x4ced430,0x299e00a]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨190,1,0,false,false,15,[0x3541436,0x578163a,0x6a1640,0x3541454,0x538165d,0x20e1aba,0x57842cd,0x68c1ad3,0x446a727,0x578432d,0x5384348,0x3384354,0x5381633,0x3d4143f,0x68c1a42,0x3d41443,0x46b1732,0x5784333,0x418a73c,0x6a1751,0x6541432,0x3541438,0x538164f,0x3541458,0x68c2873,0x418a678,0x58b1679,0xb0ac7b,0x33842ee,0x338432b,0x6a1735,0x3ca1749]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨190,1,0,false,true,12,[0x4573094,0x640b89a,0x5216230,0x239d117,0x78b123,0x56b3809,0x640d40a,0x342620c,0x680d416,0x440d424,0x440d45a,0x4573098,0x640b8b6,0x32262e5,0x32262f3,0x478b133,0x1d53137,0x478b13a,0x418b14f,0x521622c,0x680d447,0x222545e,0x565666f,0x446e68b,0x65668d,0x18162de,0x78b135,0x418b155]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨190,1,0,true,false,19,[0x578426f,0x654a8d,0x5381630,0x68c2842,0x58c2848,0x6ac1a0a,0x578429c,0x46b160c,0x6a160f,0xca1624,0x58c2833,0x68c2834,0x58c2837,0x6ac2850,0x3d414d6,0x53816e2,0x3d414e5,0x35414eb,0x354154d,0x5781614,0x418a616,0x58c2846,0x332ac5b,0x239c314,0x5384317,0x3384323,0x58c2928,0x3d41539]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨190,1,0,true,true,23,[]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨190,3,2,false,false,19,[0x6a5b06f,0x645968d,0x4570230,0x332e042,0x2398848,0x219b80a,0x189a69c,0x119d40c,0x119e60f,0x18e8424,0x2b31633,0x3d2a834,0x2b31637,0x3d2d050,0x40ee2d6,0x10ee6e2,0x56b60e5,0x68982eb,0x689834d,0x40ee214,0x18e8416,0x5330446,0x533045b,0x645d114,0x645d117,0x6458323,0x2b31728,0x689b139]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨190,3,2,false,true,13,[0x1c9d494,0x645829a,0x18ea630,0x119e609,0x239880a,0x18e840f,0x689b0ed,0x332e102,0x10ed520,0x18e840c,0x4571a24,0x3d2d060,0x645d091,0x6a5b098,0x6a5c2b6,0x56b60df,0x3d2d13a,0x689b14f,0x189a752,0x3d2d155,0x4570214,0x332e04c,0x6a5b08b,0x56b60de,0x689b0ea,0x645d109,0x18ea721]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨190,3,2,true,false,23,[]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨190,3,2,true,true,10,[0x457020a,0x219b829,0x18ea62f,0x3d2d041,0x6a5b115,0x332e12e]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨193,1,2,false,false,7,[0x4cd1432,0x3a882eb]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨193,1,2,false,true,23,[]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨193,1,2,true,false,16,[0x3b92836,0x6363840,0x5c63045,0x3a8e054,0x5c6305d,0x3a882c1,0x4cd1527,0x62d552d,0x42d5532,0x2cc9548,0x4cd054a,0x5062833,0x5c6303f,0x274c273,0x3a8e082,0x3a8e2b4,0x4b92902,0x4cd0320,0x2cc8554,0x4b92832,0x5c63038,0x5c60848,0x3a8e052,0x671506c,0x5cc8279,0x6715081,0x54ce2b5,0x2cc94ca,0x4cd152b,0x506292f,0x62d5530,0x6363935,0x2cc853f,0x5cc8549]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨193,1,2,true,true,16,[0x3a8e036,0x6715040,0x2748845,0x5c63054,0x506285d,0x308c2c1,0x42d5527,0x5cc852d,0x4cd0532,0x2cc8548,0x4cd154a,0x5c63033,0x671503f,0x6715073,0x3a88282,0x3a882b4,0x2cc8302,0x6764320,0x3995554,0x6715032,0x3a8e038,0x5062848,0x3b90852,0x2cc826c,0x54ce279,0x2cc8281,0x2cc82b5,0x5c630ca,0x42d552b,0x5cc852f,0x2cc8530,0x4cd0535,0x2cc953f,0x5cc9549]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨196,1,2,false,false,15,[0x1ce1436,0x570d43a,0x6a16640,0x5708454,0x570845d,0x350e0ba,0x1c23acd,0x47542d3,0x4754327,0x350b12d,0x570d148,0x350b154,0x5989433,0x350e63f,0x2a0e642,0x2a0e643,0x350b132,0x52a3133,0x685513c,0x4750351,0x6951632,0x570d438,0x598944f,0x2b88458,0x2a0e673,0x4750878,0x560cc79,0x2b8887b,0x6aa02ee,0x475432b,0x6856135,0x350e149]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨196,1,2,false,true,23,[]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨196,1,2,true,false,15,[0x4052836,0x52a303a,0x6856040,0x350e054,0x52a305d,0x2b884ba,0x52a30cd,0x68560d3,0x4052927,0x570d52d,0x2109548,0x2b88554,0x52e2c33,0x350b03f,0x6856042,0x350b043,0x4052932,0x570d533,0x475093c,0x4750951,0x4052832,0x350b038,0x570d04f,0x350e058,0x6856073,0x6855078,0x570d079,0x358ca7b,0x350b0ee,0x1ce152b,0x4614b35,0x5708549]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨196,1,2,true,true,21,[0x570d52c,0x6855034]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨200,1,0,false,false,8,[0x4cec208,0x1599452,0x2c2266c,0x42ec2ed,0x297420a,0x4cec20c,0x4ab422b,0x42ec335,0x4ab4230,0x1b99442,0x1b9a8a3,0x2622d17,0x2774226,0x4ce9432,0x1b99433,0x1b99436,0x5c11646,0x95166d,0x262268b,0x5532692,0x1a11ad5]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨200,1,0,false,true,14,[0x4c6b094,0x30a309a,0x54c6230,0x5055117,0x3aa3123,0x5cc6209,0x609e20a,0x62c620f,0x2623aed,0x394620c,0x62c6224,0x3985460,0x3aa3098,0x386b0b6,0x54c62df,0x4c6b102,0x855120,0x42b514f,0x3aa3155,0x5135414,0x54c544c,0x3946691,0x30a3ae5,0x62c62ea,0x39462eb,0x505512f]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨200,1,0,true,false,1,[0x285a83e,0x42ec271,0x50b429a,0x3a2271f,0x6299b49,0x1599552]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨200,1,0,true,true,2,[0x30a3038,0x30a30e5]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨203,0,3,false,false,16,[0x2d5e236,0x3165440,0x50d0245,0x8d4254,0x8d425d,0x281e2c1,0x3a65527,0x8d432d,0x50d0332,0x50d0348,0x423554a,0x2d5c233,0x615943f,0x50d0273,0x50d6282,0x61582b4,0x5190302,0x141d520,0x281e354,0x4af5432,0x8d4238,0x2d5c248,0x50d0252,0x50d026c,0x314279,0x50d0281,0x61582b5,0x3a604ca,0x3a6052b,0x8d432f,0x50d0330,0x3a65535,0x422e33f,0x8d4349]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨203,0,3,false,true,23,[]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨203,0,3,true,false,15,[0x5c82636,0x5c8663a,0x1ad3a40,0x6681654,0x1ad3a5d,0x63016ba,0x2d666cd,0x3a26d3,0x6643b27,0x8d1b2d,0x6641748,0x461754,0x5c86633,0x4af1a3f,0x4acdc42,0x4af1a43,0x8cad32,0x8d1b33,0x544273c,0x5442751,0x5c82632,0x4ca9638,0x6683a4f,0x6681658,0x3b04a73,0x5d02678,0x5d06679,0x630167b,0x4616ee,0x266672b,0x1ad3b35,0x6641749]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨203,0,3,true,true,7,[0x5c86632,0x3a26eb]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨205,0,1,false,false,4,[0x695c208,0x40a82a2,0x2118302,0x1110345,0x599420d,0x45ac216,0x695c224,0x2a1d442,0x5994230,0x599426f,0x52d62db,0x40a8335,0x35ac21a,0x5994292,0x11102a3,0xb942c1,0x2a1e2f4,0x57102fb,0x2118300,0x2118309,0x5710348]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨205,0,1,false,true,20,[0x111026c,0x6518278,0x2a1e230,0x1110242,0x52d6248,0x211826f,0x651828d,0x1cd620a,0xcd629c,0xcd6209,0x1cd620c,0x6a1e20f,0x462e224,0x5710237,0x651825b,0x6a1e2a2,0x19594bf,0x21182d6,0x11102e2,0x52d6214,0x1cd6234,0x6518246,0x35ac347,0x199434b]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨205,0,1,true,false,0,[0x211ac3e,0x3502646,0xb94a71,0x10a96e5,0x350271f,0x3281749]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨205,0,1,true,true,18,[0x3502750,0x3c46646]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨206,0,3,false,false,21,[0x565032c,0xd54234]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨206,0,3,false,true,23,[]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨206,0,3,true,false,15,[0x6a2636,0x58c663a,0xae2640,0x68c1654,0x58c665d,0x22266ba,0x1153acd,0x53826d3,0xae2727,0x68c172d,0x4469748,0x68c1754,0x2ae6633,0x6ac163f,0x2174a42,0x6ac1643,0x58c2732,0x68c1733,0x440dd3c,0x58c2751,0x6a2632,0x68c1638,0x20e664f,0x68c1658,0x3384a73,0x5382678,0x5386679,0x538667b,0x65416ee,0xae272b,0xae2735,0x68c1749]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨206,0,3,true,true,15,[0x6ac1636,0x68c163a,0x20e6640,0x58c6654,0x68c165d,0x1813aba,0xd51acd,0x53866d3,0x2ae6727,0x58c672d,0x10ea748,0x58c2754,0x6ac1633,0x20e663f,0x6ac1642,0xae2643,0x68c1732,0x58c2733,0x222673c,0x58c6751,0x2ae6632,0x58c6638,0x654164f,0x58c2658,0x6ac1673,0x5386678,0x3385c79,0x538267b,0x446e6ee,0x6ac172b,0x2226735,0x58c6749]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows5 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked5 : (rows5.all Row.checked)=true := by
  simp only [rows5,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
