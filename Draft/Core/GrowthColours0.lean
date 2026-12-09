module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 1. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨0,0,1,false,false,23,[]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨0,0,1,false,true,23,[]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨0,0,1,true,false,23,[]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨0,0,1,true,true,23,[]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨0,2,3,false,false,23,[]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨0,2,3,false,true,23,[]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨0,2,3,true,false,23,[]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨0,2,3,true,true,23,[]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨1,0,1,false,false,22,[0x35c230,0x4b9420a]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨1,0,1,false,true,2,[0x4b94238,0x2a82e5]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨1,0,1,true,false,21,[0x2a972c,0x55a2634]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨1,0,1,true,true,21,[0x150272c,0x874a34]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨2,1,2,false,false,2,[0x2d0d438,0x61562e5]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨2,1,2,false,true,11,[0x5ca4208,0x380a692]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨2,1,2,true,false,7,[0x278a832,0x66560eb]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨2,1,2,true,true,7,[0x3b0b032,0x1ae14eb]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨4,2,3,false,false,11,[0x6855408,0x598b092]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨4,2,3,false,true,18,[0x52e3150,0x52a3046]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨4,2,3,true,false,21,[0x2a0972c,0x10a4a34]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨4,2,3,true,true,21,[0x6a1272c,0x6952634]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨7,0,3,false,false,18,[0x521c350,0x68d4246]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨7,0,3,false,true,11,[0x6b14208,0x531c292]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨7,0,3,true,false,21,[0x222972c,0x1884a34]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨7,0,3,true,true,21,[0x444272c,0x6562634]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨8,3,0,false,false,18,[0x306c350,0x50b4246]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨8,3,0,false,true,22,[0x172b030,0x152b00a]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨8,3,0,true,false,7,[0x629a832,0x60594eb]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨8,3,0,true,true,7,[0x42eb032,0x4c6b0eb]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨11,3,2,false,false,11,[0x4c8d408,0x4acb092]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨11,3,2,false,true,2,[0x2d64238,0x1792ce5]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨11,3,2,true,false,7,[0x668a832,0x17960eb]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨11,3,2,true,true,7,[0x4acb032,0x3a614eb]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨13,2,1,false,false,2,[0x1995438,0x64ce2e5]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨13,2,1,false,true,22,[0x3363030,0x599540a]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨13,2,1,true,false,21,[0xa8972c,0x5992634]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨13,2,1,true,true,21,[0x111272c,0xc64a34]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨14,1,0,false,false,22,[0x10ec230,0x46b420a]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨14,1,0,false,true,18,[0x466b150,0x2b35446]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨14,1,0,true,false,7,[0x239a832,0x11994eb]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨14,1,0,true,true,7,[0x346b032,0x1d2b0eb]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨15,0,1,false,false,22,[0x1194230,0x79420a]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨15,0,1,false,true,23,[]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨15,0,1,true,false,23,[]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨15,0,1,true,true,23,[]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨15,2,3,false,false,22,[0x5313030,0x468840a]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨15,2,3,false,true,23,[]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨15,2,3,true,false,23,[]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨15,2,3,true,true,23,[]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows0 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked0 : (rows0.all Row.checked)=true := by
  simp only [rows0,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
