module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 7. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨212,0,1,false,false,13,[0x6aa0294,0x686849a,0x4584230,0x1944209,0x194420a,0xb9a80f,0x22c62ed,0x2108502,0x6aa0320,0x194420c,0x4744224,0x4585460,0x1944291,0x4744298,0x52a02b6,0x22c62df,0x52a033a,0x52a034f,0xab0352,0x3530355,0x2344214,0x458544c,0x234428b,0x44c62de,0x22c62ea,0x52a0309,0xab0321]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨212,0,1,false,true,15,[0x4744236,0x10a023a,0x6aa0240,0x52a0254,0xab025d,0x22c62ba,0x10a02cd,0x6aa02d3,0x4744327,0x3c0d52d,0x4744348,0x2b84354,0xab0233,0x52a023f,0x10a0242,0x32b0243,0x1944332,0x598d533,0x458433c,0x4584351,0x6aa0232,0x6868438,0x10a024f,0x32b0258,0x10a0273,0xc68478,0x52a0279,0x32b027b,0x6aa02ee,0x474432b,0xb9a935,0x3374349]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨212,0,1,true,false,23,[]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨212,0,1,true,true,10,[0x685660a,0x560e629,0x350ba2f,0xb9ca41,0x771715,0x405cb2e]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨212,2,3,false,false,19,[0xb9946f,0xcea68d,0x5858230,0x64e8842,0x64eb848,0x529840a,0x1973a9c,0x529840c,0xc5a60f,0x405d424,0xcec233,0xcec234,0x5298437,0xcec250,0xc596d6,0xc5c2e2,0x58582e5,0x40594eb,0x405954d,0xc59614,0x72a816,0x10b2846,0xcec25b,0x5998314,0x5998317,0x409e323,0xc5c328,0xc5a739]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨212,2,3,false,true,15,[0xcec236,0x529843a,0x529e640,0x409d454,0x64e965d,0x33704ba,0x33704cd,0x459e6d3,0x5858327,0x405d52d,0xc5c348,0x5858354,0x5298433,0x529e63f,0x64e9642,0x529a643,0x4059532,0x405d533,0x64e893c,0x5858351,0xcec232,0x409d438,0x771a4f,0x5298458,0x4599673,0x64e8878,0x64e8879,0x64e887b,0x405e2ee,0xc5c32b,0x22ee735,0x405d549]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨212,2,3,true,false,15,[0x529a636,0x64eb83a,0x22eba40,0xcec254,0x64eb85d,0x212e2ba,0x206b8cd,0x686bad3,0xc5a727,0x585ad2d,0x4059548,0x4059554,0x529e633,0xcec23f,0xcec242,0x409e243,0x64e8932,0x64e8933,0x405d53c,0x405d551,0x529a632,0x10b2838,0x529e64f,0x409e258,0x5998273,0x1135478,0xcec279,0x599e27b,0x40594ee,0xc5a72b,0x686bb35,0xc5c349]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨212,2,3,true,true,23,[]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨215,1,0,false,false,23,[]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨215,1,0,false,true,23,[]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨215,1,0,true,false,23,[]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨215,1,0,true,true,11,[0x682e608,0x588b092]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨215,2,3,false,false,23,[]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨215,2,3,false,true,22,[0xd1c230,0xb1940a]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨215,2,3,true,false,23,[]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨215,2,3,true,true,23,[]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨216,3,2,false,false,0,[0x629b03e,0x4ce8246,0x159e671,0x386d0e5,0x4ab031f,0x4c68349]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨216,3,2,false,true,11,[0x1a98408,0x1b9a692]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨216,3,2,true,false,23,[]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨216,3,2,true,true,23,[]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨219,3,0,false,false,9,[0x5441416,0x6644229,0x544142f,0x60ca641,0x8d4292,0x50f152e]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨219,3,0,false,true,18,[0x8d6350,0x566246]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨219,3,0,true,false,23,[]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨219,3,0,true,true,23,[]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨226,0,1,false,false,23,[]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨226,0,1,false,true,23,[]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨226,0,1,true,false,23,[]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨226,0,1,true,true,11,[0x4d46608,0x5421692]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨226,3,2,false,false,23,[]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨226,3,2,false,true,22,[0x6154230,0x278880a]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨226,3,2,true,false,23,[]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨226,3,2,true,true,23,[]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨228,2,1,false,false,9,[0x4612816,0x2a09429,0x3c0c22f,0x1c22641,0x2b8b092,0x6a1152e]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨228,2,1,false,true,2,[0x3350438,0x1ce02e5]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨228,2,1,true,false,23,[]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨228,2,1,true,true,23,[]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨235,1,0,false,false,13,[0x4af2894,0x50f289a,0x5434230,0x50f2809,0x283420a,0x422c20f,0x422c2ed,0x2819502,0x562d20,0x382c20c,0x422c224,0x1419460,0x38a9691,0x4af2898,0x621a8b6,0x422c2df,0x422c33a,0x422c34f,0x142c352,0x142c355,0x422c214,0x2d5944c,0x43a968b,0x422c2de,0x17ac2ea,0x4229509,0x1419521]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨235,1,0,false,true,15,[0x3a45436,0x5c8663a,0x4235440,0x6645454,0x544545d,0x3a30ba,0x5d062cd,0x63062d3,0x4af5127,0x316312d,0x27a3148,0x563154,0x5c86633,0x3a4543f,0x6303a42,0x3a45443,0x3163132,0x2d63133,0x56313c,0x563151,0x6645432,0x3886638,0x544544f,0x2835458,0x6305c73,0x4c8e678,0x5446679,0x315c7b,0x3b062ee,0x17ab12b,0x3a3135,0x6306349]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨235,1,0,true,false,23,[]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨235,1,0,true,true,9,[0x4c8e616,0x2663a29,0x3a4662f,0x3a3041,0x28f5092,0x4cab92e]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨235,3,2,false,false,12,[0x889494,0x88d49a,0x4ac8230,0x3a66117,0x4ac8323,0x60ca609,0x39280a,0x8cd40c,0x1ad0416,0x1ad0424,0x1b1265a,0x889498,0x66882b6,0x668d0e5,0x1ad04f3,0x5d13133,0x5d13137,0x5d1313a,0x668834f,0x60c962c,0x1b10447,0x5d1305e,0x614a66f,0x3a6608b,0x614968d,0x668d0de,0x1b16735,0x5d13155]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨235,3,2,false,true,15,[0x5d13036,0x1b1663a,0x1b10440,0x5d11454,0x1b1265d,0x668c2ba,0x1ad66cd,0x1ad04d3,0x88d527,0x668832d,0x5d13148,0x668c354,0x1b16633,0x1b1043f,0x27a0842,0x31a1a43,0x1b10532,0x6688333,0x88953c,0x88d551,0x315432,0x1b10438,0x1b1264f,0x31a1a58,0x2660873,0x6149678,0x6149679,0x54e27b,0x668c2ee,0x5d1312b,0x1b10535,0x668c349]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨235,3,2,true,false,16,[0x1b12636,0x5d13040,0x313845,0x1b12654,0x5d1305d,0x17904c1,0x312927,0x614a72d,0x614a732,0x889548,0x2d6094a,0x31a1a33,0x1b1663f,0x614c273,0x3a66082,0x88e2b4,0x8cd502,0x5d13120,0x5d13154,0x312832,0x1b12638,0x1794a48,0x1b16652,0x2665c6c,0x4d48279,0x54e281,0x8894b5,0x8894ca,0x668c32b,0x5d1312f,0x88d530,0x5d13135,0x668d13f,0x614a749]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨235,3,2,true,true,23,[]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨237,2,3,false,false,0,[0xb9143e,0x1112846,0xc62671,0x408e2e5,0xccc31f,0x4089549]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨237,2,3,false,true,11,[0x52d0408,0x474d092]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨237,2,3,true,false,23,[]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨237,2,3,true,true,23,[]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows6 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked6 : (rows6.all Row.checked)=true := by
  simp only [rows6,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
