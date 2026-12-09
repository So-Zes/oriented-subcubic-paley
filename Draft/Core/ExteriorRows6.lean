module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 7 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x800180e0201000800600c,0x2961,0,0xb59252149404541⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r1 : Entry := ⟨0x800180e02010008007004,0x9630,0,0x415b4982b44b070⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r2 : Entry := ⟨0x800180e02010008007008,0x6290,0,0x3b298d80056b270⟩
private theorem c2 : r2.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r3 : Entry := ⟨0x800180e02010048304000,0x9613,0,0x595b402ab449142⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r4 : Entry := ⟨0x800180e02010088304000,0x6093,0,0x2dad0154656e011⟩
private theorem c4 : r4.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r5 : Entry := ⟨0x800180e020100c8104000,0x9612,0,0x595b402ab449a02⟩
private theorem c5 : r5.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r6 : Entry := ⟨0x800180e020100c8204000,0x6092,0,0x32210854656e011⟩
private theorem c6 : r6.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r7 : Entry := ⟨0x800180e020100c8300000,0x1946,0,0xa488684898006ec⟩
private theorem c7 : r7.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r8 : Entry := ⟨0x800180e0202000800101c,0x9631,0,0x415b4912b44b046⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r9 : Entry := ⟨0x800180e0202000800201c,0x6291,0,0x3b298d10056b246⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r10 : Entry := ⟨0x800180e0202000800300c,0x946,0,0xa4885c48980048d⟩
private theorem c10 : r10.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r11 : Entry := ⟨0x800180e02020008003014,0x3960,0,0xb59252a09804a88⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r12 : Entry := ⟨0x800180e02020008003018,0x2960,0,0xb59252a09404548⟩
private theorem c12 : r12.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r13 : Entry := ⟨0x800180e02020048300010,0x6193,0,0x2dad01a8656e00a⟩
private theorem c13 : r13.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r14 : Entry := ⟨0x800180e02020088300010,0x9603,0,0x595b4046b449150⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r15 : Entry := ⟨0x800180e020200c8100010,0x6192,0,0x322108a8656e00a⟩
private theorem c15 : r15.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r16 : Entry := ⟨0x800180e020200c8200010,0x9602,0,0x595b4046b449a10⟩
private theorem c16 : r16.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r17 : Entry := ⟨0x800180e020200c8300000,0x946,0,0xa488684898006e5⟩
private theorem c17 : r17.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r18 : Entry := ⟨0x80038060200000800301c,0x9451,0,0x4a93640e9301500⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r19 : Entry := ⟨0x80038060200000800700c,0x9450,0,0x4a9364629301500⟩
private theorem c19 : r19.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r20 : Entry := ⟨0x8003806020000c8300010,0x9451,0,0x4a935b129301780⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r21 : Entry := ⟨0x8003806020000c8304000,0x9450,0,0x4a935b829301780⟩
private theorem c21 : r21.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r22 : Entry := ⟨0x80038060201000800300c,0x1945,0,0xa4c05c4898004a9⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r23 : Entry := ⟨0x80038060201000800500c,0x3951,0,0xb59252149804a81⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r24 : Entry := ⟨0x80038060201000800600c,0x2951,0,0xb59252149404541⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r25 : Entry := ⟨0x800380602010008007004,0x9530,0,0x415b4982b44b070⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r26 : Entry := ⟨0x800380602010008007008,0x5290,0,0x3b458d80056b270⟩
private theorem c26 : r26.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r27 : Entry := ⟨0x800380602010048304000,0x9513,0,0x595b402ab449142⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r28 : Entry := ⟨0x800380602010088304000,0x5093,0,0x2de50154656e011⟩
private theorem c28 : r28.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r29 : Entry := ⟨0x8003806020100c8104000,0x9512,0,0x595b402ab449a02⟩
private theorem c29 : r29.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r30 : Entry := ⟨0x8003806020100c8204000,0x5092,0,0x32050854656e011⟩
private theorem c30 : r30.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r31 : Entry := ⟨0x8003806020100c8300000,0x1945,0,0xa4c0684898006ec⟩
private theorem c31 : r31.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r32 : Entry := ⟨0x80038060202000800101c,0x9531,0,0x415b4912b44b046⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r33 : Entry := ⟨0x80038060202000800201c,0x5291,0,0x3b458d10056b246⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r34 : Entry := ⟨0x80038060202000800300c,0x945,0,0xa4c05c48980048d⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r35 : Entry := ⟨0x800380602020008003014,0x3950,0,0xb59252a09804a88⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r36 : Entry := ⟨0x800380602020008003018,0x2950,0,0xb59252a09404548⟩
private theorem c36 : r36.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r37 : Entry := ⟨0x800380602020048300010,0x5193,0,0x2de501a8656e00a⟩
private theorem c37 : r37.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r38 : Entry := ⟨0x800380602020088300010,0x9503,0,0x595b4046b449150⟩
private theorem c38 : r38.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r39 : Entry := ⟨0x8003806020200c8100010,0x5192,0,0x320508a8656e00a⟩
private theorem c39 : r39.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r40 : Entry := ⟨0x8003806020200c8200010,0x9502,0,0x595b4046b449a10⟩
private theorem c40 : r40.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r41 : Entry := ⟨0x8003806020200c8300000,0x945,0,0xa4c0684898006e5⟩
private theorem c41 : r41.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3)],by decide +kernel⟩
private def r42 : Entry := ⟨0x6018400000000000342008,0x2365,0,0x1b102a8c3600370⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(1,3),(1,8),(2,0),(2,1),(7,0),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x601900000000400000300c,0x6510,7,0x1b1611006cc8440⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x60190000000040c0300000,0x6510,7,0x1b162b006cc8ac0⟩
private theorem c44 : r44.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x601900080200400000301c,0x9461,0,0x5813640eb621300⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x601900080200400000700c,0x9460,0,0x58136462b621300⟩
private theorem c46 : r46.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x60190008020040c0300010,0x9461,0,0x42137606b621d40⟩
private theorem c47 : r47.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x60190008020040c0304000,0x9460,0,0x42137622b621d40⟩
private theorem c48 : r48.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x601900080201400000300c,0x1946,0,0xad887448ba00dac⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x601900080201400000500c,0x3961,0,0xb0125214ea04a81⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x601900080201400000600c,0x2961,0,0xb8125214b604541⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x6019000802014000007004,0x9630,0,0x4e5b4982c04b070⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x6019000802014000007008,0x2960,0,0xb012d220b606360⟩
private theorem c53 : r53.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x6019000802014040304000,0x9613,0,0x45db402ac84c181⟩
private theorem c54 : r54.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x6019000802014080304000,0x9630,0,0x4e5b4e62c84b188⟩
private theorem c55 : r55.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x60190008020140c0104000,0x9612,0,0x45db402a8c49a02⟩
private theorem c56 : r56.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x60190008020140c0204000,0x6092,0,0x36a10854176e011⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x60190008020140c0300000,0x1946,0,0xad884848bc0026a⟩
private theorem c58 : r58.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x601900080202400000101c,0x9631,0,0x4e5b4912c04b046⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x601900080202400000201c,0x2961,0,0xb012d204b606344⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x601900080202400000300c,0x946,0,0xad887448ba00da5⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x6019000802024000003014,0x3960,0,0xb01252a0ea04a88⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x6019000802024000003018,0x2960,0,0xb81252a0b604548⟩
private theorem c63 : r63.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x6019000802024040300010,0x9631,0,0x4e5b4e0ec84b181⟩
private theorem c64 : r64.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x6019000802024080300010,0x9603,0,0x45db4046c84c188⟩
private theorem c65 : r65.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x60190008020240c0100010,0x6192,0,0x36a108a8176e00a⟩
private theorem c66 : r66.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x60190008020240c0200010,0x9602,0,0x45db40468c49a10⟩
private theorem c67 : r67.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x60190008020240c0300000,0x946,0,0xad884848bc00255⟩
private theorem c68 : r68.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x601920000200400000301c,0x9451,0,0x5813640eb701300⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x601920000200400000700c,0x9450,0,0x58136462b701300⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x60192000020040c0300010,0x9451,0,0x42137606b701d40⟩
private theorem c71 : r71.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x60192000020040c0304000,0x9450,0,0x42137622b701d40⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x601920000201400000300c,0x1945,0,0xadc07448ba00dac⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x601920000201400000500c,0x3951,0,0xb0125214ea04a81⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x601920000201400000600c,0x2951,0,0xb8125214b604541⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x6019200002014000007004,0x9530,0,0x4e5b4982c04b070⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x6019200002014000007008,0x2950,0,0xb012d220b606360⟩
private theorem c77 : r77.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x6019200002014040304000,0x9513,0,0x45db402ac84c181⟩
private theorem c78 : r78.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x6019200002014080304000,0x9530,0,0x4e5b4e62c84b188⟩
private theorem c79 : r79.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x60192000020140c0104000,0x9512,0,0x45db402a8c49a02⟩
private theorem c80 : r80.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x60192000020140c0204000,0x5092,0,0x36850854176e011⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x60192000020140c0300000,0x1945,0,0xadc04848bc0026a⟩
private theorem c82 : r82.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x601920000202400000101c,0x9531,0,0x4e5b4912c04b046⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x601920000202400000201c,0x2951,0,0xb012d204b606344⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x601920000202400000300c,0x945,0,0xadc07448ba00da5⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x6019200002024000003014,0x3950,0,0xb01252a0ea04a88⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x6019200002024000003018,0x2950,0,0xb81252a0b604548⟩
private theorem c87 : r87.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x6019200002024040300010,0x9531,0,0x4e5b4e0ec84b181⟩
private theorem c88 : r88.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x6019200002024080300010,0x9503,0,0x45db4046c84c188⟩
private theorem c89 : r89.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x60192000020240c0100010,0x5192,0,0x368508a8176e00a⟩
private theorem c90 : r90.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x60192000020240c0200010,0x9502,0,0x45db40468c49a10⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x60192000020240c0300000,0x945,0,0xadc04848bc00255⟩
private theorem c92 : r92.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x6218000000000000302088,0x2365,0,0x1b102a703600346⟩
private theorem c93 : r93.HasChecks := ⟨[(0,3),(0,7),(1,3),(2,0),(2,1),(7,5),(7,6),(8,1),(8,5),(8,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x681800000000000800300c,0x6510,7,0x1b160a006cc8280⟩
private theorem c94 : r94.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(7,5),(7,6),(8,3),(8,5),(8,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x68180000000000c8300000,0x6510,7,0x1b161d006cc8740⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(7,5),(7,6),(8,3),(8,5),(8,6)],by decide +kernel⟩

def block6 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block6 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block6_checked (r : Entry) (h : r ∈ block6) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
