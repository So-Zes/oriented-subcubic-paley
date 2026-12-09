module

public import Draft.Core.BetaTipClasses
public import Draft.Core.SquareMaskPhysical

@[expose] public section

set_option Elab.async false

/-!
# Beta-patch certificates, group 1 of 4

Each square realizes one of five common templates for its identified tips.
-/

namespace Seven.BetaChart

set_option maxRecDepth 8000
set_option maxHeartbeats 0
set_option exponentiation.threshold 343

private def r0 : Key := ⟨0,0,1,2,3,
  #[0x1ffffdffbfdfe,0xffffffffbfff,0x1feffefffffff,0x1fffffbffffff,0x1fffffeffff7f,0x1fdffffffffff,0x1dfffffffffff],
  #[0x1ffffdffbfdfe,0x1ffffffffffef,0x1fffffffffffd,0xffff7fffffff,0x1fffffffffffb,0x1fffffef7ffff,0x1feffffffdfff]⟩
private theorem c0 : r0.valid=true := r0.certify_using 0x77ffffffffffffbfffffffffffffffeffff7ffffffdffffffffbffbffffffdffffffff7fffffffdffbfdfe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r0.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r1 : Key := ⟨0,2,3,0,1,
  #[0x1ffffdffbfdfe,0xffffffffbfff,0x1feffefffffff,0x1fffffbffffff,0x1fffffeffff7f,0x1fdffffffffff,0x1dfffffffffff],
  #[0x1ffffdffbfdfe,0x1ffffffffffef,0x1fffffffffffd,0xffff7fffffff,0x1fffffffffffb,0x1fffffef7ffff,0x1feffffffdfff]⟩
private theorem c1 : r1.valid=true := r1.certify_using 0x77ffffffffffffbfffffffffffffffeffff7ffffffdffffffffbffbffffffdffffffff7fffffffdffbfdfe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r1.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r2 : Key := ⟨1,0,1,2,3,
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe],
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e]⟩
private theorem c2 : r2.valid=true := r2.certify_using 0x3f7efdf3f34fef5fbf7e35fbfffffffffffffefd9a77efdfbffffffffffffffffffffffffffbf5efcfbb00 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r2.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r3 : Key := ⟨2,1,2,0,3,
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e],
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe]⟩
private theorem c3 : r3.valid=true := r3.certify_using 0x3fffffff7fffffdf7fffffffffffcffefff80ffffff7ff7fffffffffbbee03fffbfffff501d5dff9ffff80 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r3.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r4 : Key := ⟨4,2,3,0,1,
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe],
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e]⟩
private theorem c4 : r4.valid=true := r4.certify_using 0x1ffffdfff7efafd7fffefffbd3e7e77fff7feffdfbb7ffffb3befedddbfffaff5ffd7ebdfdffffefffbf7e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r4.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r5 : Key := ⟨7,0,3,1,2,
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e],
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe]⟩
private theorem c5 : r5.valid=true := r5.certify_using 0x3f7eddfbe7efafdfbd7ef9fbdfffffff7fffeefdfbf7afdbb7ffffffff7ffbfffefffffffd7bb767d79f7e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r5.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r6 : Key := ⟨8,3,0,1,2,
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe],
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e]⟩
private theorem c6 : r6.valid=true := r6.certify_using 0x7ffffffffffa3ffffffffffd1efd7fffefee8fffffffffff47cffbfefffba3fefdfbbdffd1fbf7efdfbf68 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r6.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r7 : Key := ⟨11,3,2,0,1,
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e],
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe]⟩
private theorem c7 : r7.valid=true := r7.certify_using 0x3ffd7ffebffa3fdfdbfbff7d1fffeffdfffe8fdffff77fe747ffdffffbffa3f7fffffffdd1ffffffffffe8 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r7.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r8 : Key := ⟨13,2,1,0,3,
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe],
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e]⟩
private theorem c8 : r8.valid=true := r8.certify_using 0x3bfffd1ff7afc6cffffedffbfbf7efffff7ffff473f5ffffbfbffefdfbffffffdfff7efdffffffefffbf00 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r8.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r9 : Key := ⟨14,1,0,2,3,
  #[0x1ffffefffbf7e,0x1ffffefffbe3e,0x1ffffeffebf5e,0x1efffeeff3e3e,0x1fffeefffbf76,0x1fefeefbfb776,0xff7faffebf5e],
  #[0x1ffffefffbf7e,0x17faffebf5efe,0xefbfb776fffe,0x1ffbf76fffff6,0x13e7e77fff7fe,0x17ebffff7ffde,0x7ffff7ffdfbe]⟩
private theorem c9 : r9.valid=true := r9.certify_using 0x7ffffffffffffffffffffffffffef9fbfff80ffffffffffffefdffffedfe03dffffeffeb01eb77ef9fbf00 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r9.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r10 : Key := ⟨15,0,1,2,3,
  #[0x1ffffbfff77fe,0x1ffffefffffff,0x1ffffffffff7f,0xfffffdffffff,0x1ffffffffbfff,0x1ffdffeffffff,0x1f6ffffffffff],
  #[0x1ffffbfff77fe,0xfffffffffffb,0x1feffffffffef,0x1ffbfffffffff,0x1fffffefffffd,0x17fffffffffff,0x1fffff7ffffff]⟩
private theorem c10 : r10.valid=true := r10.certify_using 0x7dbffffffffffffbffdffffffffffffffbfff7ffffeffffffffffffffffdffffffdfffffffffffbfff77fe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r10.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r11 : Key := ⟨15,2,3,0,1,
  #[0x1ffffbfff77fe,0x1ffffefffffff,0x1ffffffffff7f,0xfffffdffffff,0x1ffffffffbfff,0x1ffdffeffffff,0x1f6ffffffffff],
  #[0x1ffffbfff77fe,0xfffffffffffb,0x1feffffffffef,0x1ffbfffffffff,0x1fffffefffffd,0x17fffffffffff,0x1fffff7ffffff]⟩
private theorem c11 : r11.valid=true := r11.certify_using 0x7dbffffffffffffbffdffffffffffffffbfff7ffffeffffffffffffffffdffffffdfffffffffffbfff77fe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r11.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r12 : Key := ⟨18,3,2,0,1,
  #[0x1fffffffffffe,0x1bf7ff7ff7eff,0x17fefbfbeffff,0x1efbfbe7eff3f,0x1efbeff7ff7ff,0x17eefefbf7ef7,0xbf7ef7ffb7df],
  #[0x1fffffffffffe,0x17effefb7dfde,0x1efbf7ef7ff76,0x17fffeff7dffe,0xff7f77ff9fbe,0x1ffff77ff9ffe,0x1ffbf7ff7ff7e]⟩
private theorem c12 : r12.valid=true := r12.certify_using 0x37fc37fffffeff9ffffbfd1dffffedbedfffffdfffd747ffeff7ffffebafffbff3fffff9fffffffffffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r12.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r13 : Key := ⟨20,0,1,2,3,
  #[0x119a7e35fbf7e,0x1fffff7ffffff,0x17fffffffffff,0x19fbf769dbbf7,0x1ffbfffffffff,0x17e35fb77ef5f,0x69ebe7efdfbf],
  #[0x119a7e35fbf7e,0x1ebe7efdfbf34,0x1fb77ef5fbf1a,0x1ffffffffdfff,0x1bbf7ef9fbf46,0x1ffff7fffffff,0x1fffffff7ffff]⟩
private theorem c13 : r13.valid=true := r13.certify_using 0x2fffadffe68fefddfdfcd6dbfbf7eeffff6ffffde373f3fbbfbffafdfaffffffdfff7cfcffffffefffbf7e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r13.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r14 : Key := ⟨20,2,3,0,1,
  #[0x1ffffefffbf7e,0x1ffefffbe7e7f,0x1effebf7ebfff,0x1ffbc6e7e7f77,0x1bf7eeffff6ff,0x17eefefe6b6df,0xbffeb7ff9a3f],
  #[0x1ffffefffbf7e,0x1febfefba3f5e,0x1effe86ffbf76,0x1fffeefffbf76,0x7f7fefffb43e,0x1ffffeffebf5e,0x1ffffefffbe3e]⟩
private theorem c14 : r14.valid=true := r14.certify_using 0x2fffadffe68fefddfdfcd6dbfbf7eeffff6ffffde373f3fbbfbffafdfaffffffdfff7cfcffffffefffbf7e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r14.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r15 : Key := ⟨27,1,2,0,3,
  #[0x1fffffffffffe,0x1bf7ff7ff7eff,0x17fefbfbeffff,0x1efbfbe7eff3f,0x1efbeff7ff7ff,0x17eefefbf7ef7,0xbf7ef7ffb7df],
  #[0x1fffffffffffe,0x17effefb7dfde,0x1efbf7ef7ff76,0x17fffeff7dffe,0xff7f77ff9fbe,0x1ffff77ff9ffe,0x1ffbf7ff7ff7e]⟩
private theorem c15 : r15.valid=true := r15.certify_using 0x3fb6f7fe7fffffdf7b9ffdbfffffafffcffdf7bffff7cf6ffffffffff3bafffff5ffffddefddfffbfffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r15.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r16 : Key := ⟨29,1,0,2,3,
  #[0xbeeffe7fff80,0x17ffffeffffdf,0xffbffffffff7,0x1fefdf01fff9f,0x1fefff7ffffbf,0xfc07ffefffb7,0x3fffefffbd7],
  #[0xbeeffe7fff80,0x1fffefffbd780,0x1ffffdff77e80,0x1efffff7ffeff,0x1ffff3ffefd80,0x1ffeeffbfffff,0x1bf7ffffeffff]⟩
private theorem c16 : r16.valid=true := r16.certify_using 0x3ffffdfdf7efefdfeffefffbebf7a3fffe7ffffdfbf7feffbfbfeef9d1fffffddfff7a8dfffffc6fe69a7e 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r16.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r17 : Key := ⟨29,2,3,0,1,
  #[0x1fffc6fe69a7e,0x1feefffbd46ff,0x1effbbe747fff,0x1ffbf7effdff7,0xbf7a3fffe7ff,0x17eff7ff7ffdf,0xfffff7f7dfbf],
  #[0x1fffc6fe69a7e,0x1ffffe7ffbf7e,0x17fffefffbf7e,0x1ffffcffebf1a,0x1ffbfefffbf7e,0x1ffffeffbbe34,0x1fffeefffbd46]⟩
private theorem c17 : r17.valid=true := r17.certify_using 0x3ffffdfdf7efefdfeffefffbebf7a3fffe7ffffdfbf7feffbfbfeef9d1fffffddfff7a8dfffffc6fe69a7e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r17.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r18 : Key := ⟨36,0,3,1,2,
  #[0x1fffffffffffe,0x1bf7ff7ff7eff,0x17fefbfbeffff,0x1efbfbe7eff3f,0x1efbeff7ff7ff,0x17eefefbf7ef7,0xbf7ef7ffb7df],
  #[0x1fffffffffffe,0x17effefb7dfde,0x1efbf7ef7ff76,0x17fffeff7dffe,0xff7f77ff9fbe,0x1ffff77ff9ffe,0x1ffbf7ff7ff7e]⟩
private theorem c18 : r18.valid=true := r18.certify_using 0x7feffbbbffff9fffbeffffefd7fbffef7dfbebf7fffffddff5fbfddfff7fd9ff7eefefffbd7fbff7fffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r18.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r19 : Key := ⟨39,2,3,0,1,
  #[0x1fffffffffffe,0x17effefb7dfde,0x1efbf7ef7ff76,0x17fffeff7dffe,0xff7f77ff9fbe,0x1ffff77ff9ffe,0x1ffbf7ff7ff7e],
  #[0x1fffffffffffe,0x1bf7ff7ff7eff,0x17fefbfbeffff,0x1efbfbe7eff3f,0x1efbeff7ff7ff,0x17eefefbf7ef7,0xbf7ef7ffb7df]⟩
private theorem c19 : r19.valid=true := r19.certify_using 0x7fefdffdffdfbfffeefff3ffcff7f77ff9fbebffff7fbefff7befdfbdffddafdffdf6fbfbdfffffffffffe 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r19.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r20 : Key := ⟨40,0,1,2,3,
  #[0xbeeffe7fff80,0x1fffefffbd780,0x1ffffdff77e80,0x1efffff7ffeff,0x1ffff3ffefd80,0x1ffeeffbfffff,0x1bf7ffffeffff],
  #[0xbeeffe7fff80,0x17ffffeffffdf,0xffbffffffff7,0x1fefdf01fff9f,0x1fefff7ffffbf,0xfc07ffefffb7,0x3fffefffbd7]⟩
private theorem c20 : r20.valid=true := r20.certify_using 0x7ffdbbf7dffa3f7ff7fbffcd1fffffbffffe8fdfbffff5bf47f7ffffffffa3bfffffffffd1e75efdbefee8 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r20.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r21 : Key := ⟨40,3,2,0,1,
  #[0x1fffc6fe69a7e,0x1ffffe7ffbf7e,0x17fffefffbf7e,0x1ffffcffebf1a,0x1ffbfefffbf7e,0x1ffffeffbbe34,0x1fffeefffbd46],
  #[0x1fffc6fe69a7e,0x1feefffbd46ff,0x1effbbe747fff,0x1ffbf7effdff7,0xbf7a3fffe7ff,0x17eff7ff7ffdf,0xfffff7f7dfbf]⟩
private theorem c21 : r21.valid=true := r21.certify_using 0x7ffdbbf7dffa3f7ff7fbffcd1fffffbffffe8fdfbffff5bf47f7ffffffffa3bfffffffffd1e75efdbefee8 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r21.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r22 : Key := ⟨43,1,0,2,3,
  #[0x119a7e35fbf7e,0x1ebe7efdfbf34,0x1fb77ef5fbf1a,0x1ffffffffdfff,0x1bbf7ef9fbf46,0x1ffff7fffffff,0x1fffffff7ffff],
  #[0x119a7e35fbf7e,0x1fffff7ffffff,0x17fffffffffff,0x19fbf769dbbf7,0x1ffbfffffffff,0x17e35fb77ef5f,0x69ebe7efdfbf]⟩
private theorem c22 : r22.valid=true := r22.certify_using 0x7effffffffba3ffeffffdffd0f9fddfff7ee8ffff7feffff477ffbfb2fdfa3fdef77fdf3d1ffffffffffe8 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r22.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r23 : Key := ⟨43,3,2,0,1,
  #[0x1ffffefffbf7e,0x1febfefba3f5e,0x1effe86ffbf76,0x1fffeefffbf76,0x7f7fefffb43e,0x1ffffeffebf5e,0x1ffffefffbe3e],
  #[0x1ffffefffbf7e,0x1ffefffbe7e7f,0x1effebf7ebfff,0x1ffbc6e7e7f77,0x1bf7eeffff6ff,0x17eefefe6b6df,0xbffeb7ff9a3f]⟩
private theorem c23 : r23.valid=true := r23.certify_using 0x7effffffffba3ffeffffdffd0f9fddfff7ee8ffff7feffff477ffbfb2fdfa3fdef77fdf3d1ffffffffffe8 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r23.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def keys0 : List Key := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23]

private theorem certified : (keys0.all Key.valid) = true := by
  simp only [keys0,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,Bool.true_and]

theorem valid0 (r : Key) (mem : r ∈ keys0) : r.valid = true :=
  List.all_eq_true.1 certified r mem

end Seven.BetaChart
