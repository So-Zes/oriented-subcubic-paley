module

public import Draft.Core.BoundedQuery

@[expose] public section

/-! Checked centre pairs and disjoint arc pairs on the bounded cubic models. -/

namespace Seven.Bounded

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def r0 : ℕ := 0x11a060000400000300e
private theorem c0 : plain r0=true := by decide +kernel

private def r1 : ℕ := 0x11a060000400000340c
private theorem c1 : plain r1=true := by decide +kernel

private def r2 : ℕ := 0x11a06000040c0300002
private theorem c2 : plain r2=true := by decide +kernel

private def r3 : ℕ := 0x11a06000040c0300400
private theorem c3 : plain r3=true := by decide +kernel

private def r4 : ℕ := 0x4088310080040304400
private theorem c4 : plain r4=true := by decide +kernel

private def r5 : ℕ := 0x1802000082140200100e
private theorem c5 : plain r5=true := by decide +kernel

private def r6 : ℕ := 0x1a014008200000802414
private theorem c6 : plain r6=true := by decide +kernel

private def r7 : ℕ := 0x58100404000000b12008
private theorem c7 : plain r7=true := by decide +kernel

private def r8 : ℕ := 0x5810041000100000300e
private theorem c8 : plain r8=true := by decide +kernel

private def r9 : ℕ := 0x5810041000100000340c
private theorem c9 : plain r9=true := by decide +kernel

private def r10 : ℕ := 0x581004100010c0300002
private theorem c10 : plain r10=true := by decide +kernel

private def r11 : ℕ := 0x581004100010c0300400
private theorem c11 : plain r11=true := by decide +kernel

private def r12 : ℕ := 0x58102400000000b02028
private theorem c12 : plain r12=true := by decide +kernel

private def r13 : ℕ := 0x5810840000000200300e
private theorem c13 : plain r13=true := by decide +kernel

private def r14 : ℕ := 0x5810840000000200340c
private theorem c14 : plain r14=true := by decide +kernel

private def r15 : ℕ := 0x581084000000c2300002
private theorem c15 : plain r15=true := by decide +kernel

private def r16 : ℕ := 0x581084000000c2300400
private theorem c16 : plain r16=true := by decide +kernel

private def r17 : ℕ := 0x200180700000000b02088
private theorem c17 : plain r17=true := by decide +kernel

private def r18 : ℕ := 0x2001a0600000000b02088
private theorem c18 : plain r18=true := by decide +kernel

private def r19 : ℕ := 0x80018070000000800300e
private theorem c19 : plain r19=true := by decide +kernel

private def r20 : ℕ := 0x80018070000000800340c
private theorem c20 : plain r20=true := by decide +kernel

private def r21 : ℕ := 0x8001807000000c8300002
private theorem c21 : plain r21=true := by decide +kernel

private def r22 : ℕ := 0x8001807000000c8300400
private theorem c22 : plain r22=true := by decide +kernel

private def r23 : ℕ := 0x8001a060000000800300e
private theorem c23 : plain r23=true := by decide +kernel

private def r24 : ℕ := 0x8001a060000000800340c
private theorem c24 : plain r24=true := by decide +kernel

private def r25 : ℕ := 0x8001a06000000c8300002
private theorem c25 : plain r25=true := by decide +kernel

private def r26 : ℕ := 0x8001a06000000c8300400
private theorem c26 : plain r26=true := by decide +kernel

private def r27 : ℕ := 0x6018400100000000b42008
private theorem c27 : plain r27=true := by decide +kernel

private def r28 : ℕ := 0x6018420000000000b42008
private theorem c28 : plain r28=true := by decide +kernel

private def r29 : ℕ := 0x601900010000400000300e
private theorem c29 : plain r29=true := by decide +kernel

private def r30 : ℕ := 0x601900010000400000340c
private theorem c30 : plain r30=true := by decide +kernel

private def r31 : ℕ := 0x60190001000040c0300002
private theorem c31 : plain r31=true := by decide +kernel

private def r32 : ℕ := 0x60190001000040c0300400
private theorem c32 : plain r32=true := by decide +kernel

private def r33 : ℕ := 0x601902000000400000300e
private theorem c33 : plain r33=true := by decide +kernel

private def r34 : ℕ := 0x601902000000400000340c
private theorem c34 : plain r34=true := by decide +kernel

private def r35 : ℕ := 0x60190200000040c0300002
private theorem c35 : plain r35=true := by decide +kernel

private def r36 : ℕ := 0x60190200000040c0300400
private theorem c36 : plain r36=true := by decide +kernel

def full1 : List ℕ := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36]

theorem full1_checked : (full1.all plain)=true := by
  simp only [full1,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,Bool.true_and]

end Seven.Bounded
