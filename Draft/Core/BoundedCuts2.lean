module

public import Draft.Core.BoundedQuery

@[expose] public section

/-! Checked centre pairs and disjoint arc pairs on the bounded cubic models. -/

namespace Seven.Bounded

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def r0 : ℕ := 0x6218000100000000b02088
private theorem c0 : plain r0=true := by decide +kernel

private def r1 : ℕ := 0x6218020000000000b02088
private theorem c1 : plain r1=true := by decide +kernel

private def r2 : ℕ := 0x681800010000000800300e
private theorem c2 : plain r2=true := by decide +kernel

private def r3 : ℕ := 0x681800010000000800340c
private theorem c3 : plain r3=true := by decide +kernel

private def r4 : ℕ := 0x68180001000000c8300002
private theorem c4 : plain r4=true := by decide +kernel

private def r5 : ℕ := 0x68180001000000c8300400
private theorem c5 : plain r5=true := by decide +kernel

private def r6 : ℕ := 0x681802000000000800300e
private theorem c6 : plain r6=true := by decide +kernel

private def r7 : ℕ := 0x681802000000000800340c
private theorem c7 : plain r7=true := by decide +kernel

private def r8 : ℕ := 0x68180200000000c8300002
private theorem c8 : plain r8=true := by decide +kernel

private def r9 : ℕ := 0x68180200000000c8300400
private theorem c9 : plain r9=true := by decide +kernel

private def r10 : ℕ := 0x80000138060201400000700c
private theorem c10 : plain r10=true := by decide +kernel

private def r11 : ℕ := 0x8000013806020140c0304000
private theorem c11 : plain r11=true := by decide +kernel

private def r12 : ℕ := 0x80000138060202400000301c
private theorem c12 : plain r12=true := by decide +kernel

private def r13 : ℕ := 0x8000013806020240c0300010
private theorem c13 : plain r13=true := by decide +kernel

private def r14 : ℕ := 0x80080038060201000800700c
private theorem c14 : plain r14=true := by decide +kernel

private def r15 : ℕ := 0x8008003806020100c8304000
private theorem c15 : plain r15=true := by decide +kernel

private def r16 : ℕ := 0x80080038060202000800301c
private theorem c16 : plain r16=true := by decide +kernel

private def r17 : ℕ := 0x8008003806020200c8300010
private theorem c17 : plain r17=true := by decide +kernel

private def r18 : ℕ := 0x80601920000201400000700c
private theorem c18 : plain r18=true := by decide +kernel

private def r19 : ℕ := 0x8060192000020140c0304000
private theorem c19 : plain r19=true := by decide +kernel

private def r20 : ℕ := 0x80601920000202400000301c
private theorem c20 : plain r20=true := by decide +kernel

private def r21 : ℕ := 0x8060192000020240c0300010
private theorem c21 : plain r21=true := by decide +kernel

private def r22 : ℕ := 0x80681820000201000800700c
private theorem c22 : plain r22=true := by decide +kernel

private def r23 : ℕ := 0x8068182000020100c8304000
private theorem c23 : plain r23=true := by decide +kernel

private def r24 : ℕ := 0x80681820000202000800301c
private theorem c24 : plain r24=true := by decide +kernel

private def r25 : ℕ := 0x8068182000020200c8300010
private theorem c25 : plain r25=true := by decide +kernel

private def r26 : ℕ := 0xc0000138060001400000700c
private theorem c26 : plain r26=true := by decide +kernel

private def r27 : ℕ := 0xc000013806000140c0304000
private theorem c27 : plain r27=true := by decide +kernel

private def r28 : ℕ := 0xc0000138060002400000301c
private theorem c28 : plain r28=true := by decide +kernel

private def r29 : ℕ := 0xc000013806000240c0300010
private theorem c29 : plain r29=true := by decide +kernel

private def r30 : ℕ := 0xc0080038060001000800700c
private theorem c30 : plain r30=true := by decide +kernel

private def r31 : ℕ := 0xc008003806000100c8304000
private theorem c31 : plain r31=true := by decide +kernel

private def r32 : ℕ := 0xc0080038060002000800301c
private theorem c32 : plain r32=true := by decide +kernel

private def r33 : ℕ := 0xc008003806000200c8300010
private theorem c33 : plain r33=true := by decide +kernel

private def r34 : ℕ := 0xc0601920000001400000700c
private theorem c34 : plain r34=true := by decide +kernel

private def r35 : ℕ := 0xc060192000000140c0304000
private theorem c35 : plain r35=true := by decide +kernel

private def r36 : ℕ := 0xc0601920000002400000301c
private theorem c36 : plain r36=true := by decide +kernel

def full2 : List ℕ := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36]

theorem full2_checked : (full2.all plain)=true := by
  simp only [full2,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,Bool.true_and]

end Seven.Bounded
