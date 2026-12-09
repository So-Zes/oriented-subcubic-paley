module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 8. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨240,0,1,false,false,23,[]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨240,0,1,false,true,23,[]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨240,0,1,true,false,23,[]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨240,0,1,true,true,23,[]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨240,2,3,false,false,23,[]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨240,2,3,false,true,23,[]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨240,2,3,true,false,23,[]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨240,2,3,true,true,23,[]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨241,0,1,false,false,7,[0x4c45432,0x27062eb]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨241,0,1,false,true,18,[0x3a34350,0x6360246]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨241,0,1,true,false,7,[0x6762c32,0x39916eb]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨241,0,1,true,true,22,[0x294e630,0x294e60a]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨242,1,2,false,false,21,[0x519c32c,0x60e9a34]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨242,1,2,false,true,22,[0x519c230,0x2d2820a]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨242,1,2,true,false,21,[0x28e9b2c,0x60ea834]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨242,1,2,true,true,2,[0x5c98838,0x439b0e5]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨244,2,3,false,false,7,[0x1135432,0x40994eb]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨244,2,3,false,true,2,[0x1135438,0xcec2e5]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨244,2,3,true,false,7,[0x599ac32,0x409e2eb]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨244,2,3,true,true,11,[0x64e8808,0x405d492]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨247,0,3,false,false,7,[0x1d05432,0x46862eb]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨247,0,3,false,true,22,[0xaf4230,0xd5a80a]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨247,0,3,true,false,7,[0x57a2c32,0x68d16eb]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨247,0,3,true,true,18,[0x588e750,0x3315c46]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨248,3,0,false,false,21,[0x674432c,0x3b82834]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨248,3,0,false,true,11,[0x98d408,0x3a25092]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨248,3,0,true,false,21,[0x3aa1b2c,0x4a0ac34]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨248,3,0,true,true,18,[0x152e750,0x2c26646]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨251,3,2,false,false,21,[0x615c32c,0x31aa834]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨251,3,2,false,true,18,[0x615c350,0x31aa846]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨251,3,2,true,false,21,[0x38a9b2c,0x422ac34]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨251,3,2,true,true,11,[0x2d58808,0x141ca92]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨253,2,1,false,false,7,[0x4075432,0x2a194eb]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨253,2,1,false,true,11,[0x4075408,0x45a9692]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨253,2,1,true,false,7,[0x6a1ac32,0x211e2eb]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨253,2,1,true,true,2,[0x35a8838,0x1c1a6e5]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨254,1,0,false,false,21,[0x578432c,0x6ac1a34]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨254,1,0,false,true,2,[0x680d438,0x34262e5]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨254,1,0,true,false,21,[0x2ae1b2c,0x6ac2834]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨254,1,0,true,true,22,[0x446e630,0x189dc0a]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨255,0,1,false,false,23,[]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨255,0,1,false,true,23,[]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨255,0,1,true,false,23,[]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨255,0,1,true,true,22,[0x454e630,0x688e60a]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨255,2,3,false,false,23,[]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨255,2,3,false,true,23,[]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨255,2,3,true,false,23,[]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨255,2,3,true,true,22,[0x115d430,0x47ae00a]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows7 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked7 : (rows7.all Row.checked)=true := by
  simp only [rows7,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
