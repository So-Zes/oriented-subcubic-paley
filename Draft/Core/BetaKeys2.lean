module

public import Draft.Core.BetaTipClasses
public import Draft.Core.SquareMaskPhysical

@[expose] public section

set_option Elab.async false

/-!
# Beta-patch certificates, group 3 of 4

Each square realizes one of five common templates for its identified tips.
-/

namespace Seven.BetaChart

set_option maxRecDepth 8000
set_option maxHeartbeats 0
set_option exponentiation.threshold 343

private def r0 : Key := ⟨129,2,1,0,3,
  #[0x1fffffffffffe,0x17effefb7dfde,0x1efbf7ef7ff76,0x17fffeff7dffe,0xff7f77ff9fbe,0x1ffff77ff9ffe,0x1ffbf7ff7ff7e],
  #[0x1fffffffffffe,0x1bf7ff7ff7eff,0x17fefbfbeffff,0x1efbfbe7eff3f,0x1efbeff7ff7ff,0x17eefefbf7ef7,0xbf7ef7ffb7df]⟩
private theorem c0 : r0.valid=true := r0.certify_using 0x6ffffe7ff8bbfafdfffd8fffbff7ffffffffffeec5fbffffdfbfffffffffffffffff7fffffffff5ff3dd80 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r0.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r1 : Key := ⟨130,1,0,2,3,
  #[0x1fffc6fe69a7e,0x1ffffe7ffbf7e,0x17fffefffbf7e,0x1ffffcffebf1a,0x1ffbfefffbf7e,0x1ffffeffbbe34,0x1fffeefffbd46],
  #[0x1fffc6fe69a7e,0x1feefffbd46ff,0x1effbbe747fff,0x1ffbf7effdff7,0xbf7a3fffe7ff,0x17eff7ff7ffdf,0xfffff7f7dfbf]⟩
private theorem c1 : r1.valid=true := r1.certify_using 0x6fdfffffbffffffddff7fffffffff3ffefd80f7ffffbfff7ffffff7fddfa03fffdfff7af00beeffe7fff80 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r1.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r2 : Key := ⟨130,2,3,0,1,
  #[0xbeeffe7fff80,0x1fffefffbd780,0x1ffffdff77e80,0x1efffff7ffeff,0x1ffff3ffefd80,0x1ffeeffbfffff,0x1bf7ffffeffff],
  #[0xbeeffe7fff80,0x17ffffeffffdf,0xffbffffffff7,0x1fefdf01fff9f,0x1fefff7ffffbf,0xfc07ffefffb7,0x3fffefffbd7]⟩
private theorem c2 : r2.valid=true := r2.certify_using 0x6fdfffffbffffffddff7fffffffff3ffefd80f7ffffbfff7ffffff7fddfa03fffdfff7af00beeffe7fff80 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r2.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r3 : Key := ⟨141,0,1,2,3,
  #[0x1fffffffffffe,0x17effefb7dfde,0x1efbf7ef7ff76,0x17fffeff7dffe,0xff7f77ff9fbe,0x1ffff77ff9ffe,0x1ffbf7ff7ff7e],
  #[0x1fffffffffffe,0x1bf7ff7ff7eff,0x17fefbfbeffff,0x1efbfbe7eff3f,0x1efbeff7ff7ff,0x17eefefbf7ef7,0xbf7ef7ffb7df]⟩
private theorem c3 : r3.valid=true := r3.certify_using 0x5dfffec3fd7bf173bfff6fffbfffffffffffffeb3cafffdfdffffffffffffffffffffffffffffbfffdef80 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r3.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r4 : Key := ⟨142,1,0,2,3,
  #[0x1ffffefffbf7e,0x1febfefba3f5e,0x1effe86ffbf76,0x1fffeefffbf76,0x7f7fefffb43e,0x1ffffeffebf5e,0x1ffffefffbe3e],
  #[0x1ffffefffbf7e,0x1ffefffbe7e7f,0x1effebf7ebfff,0x1ffbc6e7e7f77,0x1bf7eeffff6ff,0x17eefefe6b6df,0xbffeb7ff9a3f]⟩
private theorem c4 : r4.valid=true := r4.certify_using 0x7ff7ffffffffffffffbfffffffff3efdffb80fbfffffffffffefd7fff6fe03f7ffff9fde015dbbf3fdef80 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r4.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r5 : Key := ⟨142,3,2,0,1,
  #[0x119a7e35fbf7e,0x1ebe7efdfbf34,0x1fb77ef5fbf1a,0x1ffffffffdfff,0x1bbf7ef9fbf46,0x1ffff7fffffff,0x1fffffff7ffff],
  #[0x119a7e35fbf7e,0x1fffff7ffffff,0x17fffffffffff,0x19fbf769dbbf7,0x1ffbfffffffff,0x17e35fb77ef5f,0x69ebe7efdfbf]⟩
private theorem c5 : r5.valid=true := r5.certify_using 0x7ff7ffffffffffffffbfffffffff3efdffb80fbfffffffffffefd7fff6fe03f7ffff9fde015dbbf3fdef80 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r5.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r6 : Key := ⟨145,0,3,1,2,
  #[0x7ebff6ffffff,0x2fbff77fff57,0x13e2ff7ffbfb7,0x1ffffffffffff,0x17fafe63fff9f,0x1ffffffffffff,0x1ffffffffffff],
  #[0x7ebff6ffffff,0x1ffffffffffff,0x1ffffffffffff,0x2fffff3f57f7,0x1ffffffffffff,0x1ff6f363ff7df,0x1ae2fbff77fbf]⟩
private theorem c6 : r6.valid=true := r6.certify_using 0x7fffffffffeffffffffffffbfddbf6fffcb7ffffffffffffbd7fe5afdefffffbffe7cb3efffff9ffedebff 2
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r6.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r7 : Key := ⟨146,2,3,0,1,
  #[0x1ffffffffffff,0xfffe7fffdf7f,0x1fefffff79eff,0xfffff7b61fbf,0x1ffff6ef6ffff,0x1ff3f7effd677,0x16efe2ff7ffdf],
  #[0x1ffffffffffff,0xfe2ff7ffdfb7,0x17efff637ff9f,0xfeefffffffb7,0x2fbf7effffd7,0xbffffeffffd7,0x1fefffe7fff9f]⟩
private theorem c7 : r7.valid=true := r7.certify_using 0x5bbf8bfdfff7ffe7efdffacefffff6ef6ffff7ffffbdb0fdfffbffffde7bfdfffcffffbeffffffffffffff 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r7.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r8 : Key := ⟨151,1,0,2,3,
  #[0x1ffffffffffff,0x1ffaf7ef63ff7,0xfffe277fdfbf,0x1fefe7ff7fff7,0x13efffff7d65f,0xfffffff6dfdf,0x1ffff7effdebf],
  #[0x1ffffffffffff,0x1ff7efffebf7f,0x1fffeefbfbeff,0x1ffee2fbf3eff,0x1efffeffefe7f,0x1bf7efff6377f,0x1efffaf7ed67f]⟩
private theorem c8 : r8.valid=true := r8.certify_using 0x7fffffffffffffffffffffffffbfdefc5bbfbfffffffffffffffd7ff3e2df7f7e2dfdff6df5dbd73e7dbff 2
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r8.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r9 : Key := ⟨152,2,3,0,1,
  #[0x1ffffffffffff,0x1ff7efffebf7f,0x1fffeefbfbeff,0x1ffee2fbf3eff,0x1efffeffefe7f,0x1bf7efff6377f,0x1efffaf7ed67f],
  #[0x1ffffffffffff,0x1ffaf7ef63ff7,0xfffe277fdfbf,0x1fefe7ff7fff7,0x13efffff7d65f,0xfffffff6dfdf,0x1ffff7effdebf]⟩
private theorem c9 : r9.valid=true := r9.certify_using 0x7bffebdfb59ff7efdffec6effefffeffefe7ffff717df9f7fffffbbefefbfffefdfffd7effffffffffffff 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r9.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r10 : Key := ⟨155,1,2,0,3,
  #[0x1fffebffe76ff,0x16fafbf36ff7f,0x1af3e777fb7ff,0x1ffffffffffff,0x13f6fe7bf5eff,0x1ffffffffffff,0x1ffffffffffff],
  #[0x1fffebffe76ff,0x1ffffffffffff,0x1ffffffffffff,0x1af7ebfff3777,0x1ffffffffffff,0x1efffaf3e775f,0x1ff6fafbf36bf]⟩
private theorem c10 : r10.valid=true := r10.certify_using 0x7fdbafff9fffffffd7e7fedffffffaf7f3fefd7ffffff3b7ffffbffffcddef7fff5fffeefbffffffffffff 2
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r10.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r11 : Key := ⟨157,1,0,2,3,
  #[0x1ffffffffffff,0xfe2ff7ffdfb7,0x17efff637ff9f,0xfeefffffffb7,0x2fbf7effffd7,0xbffffeffffd7,0x1fefffe7fff9f],
  #[0x1ffffffffffff,0xfffe7fffdf7f,0x1fefffff79eff,0xfffff7b61fbf,0x1ffff6ef6ffff,0x1ff3f7effd677,0x16efe2ff7ffdf]⟩
private theorem c11 : r11.valid=true := r11.certify_using 0x7ffffffffffffffffffffffffebdd8ffbf9fffffffffffffffdff77e2cf7fffeefbbd7e2fffffb1ff145ff 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r11.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r12 : Key := ⟨177,0,3,1,2,
  #[0x1fffffffffffe,0x1ffff3ff7ffbe,0x1ffff7fffd7de,0x1ffff7f7fd65e,0x1fffffff75ff6,0x1ffee2ff7ffbe,0x1bffffff61ff6],
  #[0x1fffffffffffe,0x1fffff63fb6df,0x2fffeffe7ff7,0x1ff6fb6ffffff,0x1fe2ebfffff3f,0x1aebfffff7fff,0x7fffff3ff7ff]⟩
private theorem c12 : r12.valid=true := r12.certify_using 0x7fbffef96afffbff2dddbffffffffffffffbf7efcffffe5bffffffffffffdfffffffffffbfd9f76bd79f7e 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r12.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r13 : Key := ⟨183,0,1,2,3,
  #[0x1fffffffffffe,0x1fffff63fb6df,0x2fffeffe7ff7,0x1ff6fb6ffffff,0x1fe2ebfffff3f,0x1aebfffff7fff,0x7fffff3ff7ff],
  #[0x1fffffffffffe,0x1ffff3ff7ffbe,0x1ffff7fffd7de,0x1ffff7f7fd65e,0x1fffffff75ff6,0x1ffee2ff7ffbe,0x1bffffff61ff6]⟩
private theorem c13 : r13.valid=true := r13.certify_using 0x77ed5ff9fedbffbfaef9f37fbffffffffffffbdfef5f3edfdffffffffffffffffffffffffffbf5efcfbb7e 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r13.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r14 : Key := ⟨184,1,0,2,3,
  #[0xfefb7ef5cf96,0x1fffffff7d67f,0x1ffff7ff63fff,0x1ffbf762ffaff,0x1fffe2fffdfff,0x17e2cfff7fbff,0x2ffdf7eedfff],
  #[0xfefb7ef5cf96,0x1fdffeedfbf96,0xfbffebffff16,0x1ffffbfffff96,0x1def7ffffbf16,0x1ffffffff7f96,0x1fffffffff796]⟩
private theorem c14 : r14.valid=true := r14.certify_using 0x7fffbfffcffffffff5ffffdffbf7efdf8b76fffffffff7bbffbf7ebdfbb1efefd59f7e7dfbeb76ef9ebe7e 4
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r14.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r15 : Key := ⟨184,2,3,0,1,
  #[0x1eb76ef9ebe7e,0x1f7eacfbf3efd,0x1efdfaf7eec7b,0x1fffffffef77f,0x1bf7efdf8b76f,0x1ffffaffffeff,0x1fffeffff3fff],
  #[0x1eb76ef9ebe7e,0x1feffff3fffff,0x1affffeffffff,0x1f8b76fdfbf7e,0xff6fffffffff,0x5bf7efd7bf7e,0x1fbf7e2df9f7e]⟩
private theorem c15 : r15.valid=true := r15.certify_using 0x7fffbfffcffffffff5ffffdffbf7efdf8b76fffffffff7bbffbf7ebdfbb1efefd59f7e7dfbeb76ef9ebe7e 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r15.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r16 : Key := ⟨190,1,0,2,3,
  #[0x1ffffffffff96,0xffbbfebfd61f,0xeefff7f62fd7,0xfffff63ffff7,0x17e7e2efdffb7,0x1fe2ffeffffdf,0x2effffffffbf],
  #[0x1ffffffffff96,0xffffffffff16,0x1feffffffbf96,0xfdfff77f7e16,0x1ffffeeffff96,0x1dfaeeefff796,0x13effbbfebf96]⟩
private theorem c16 : r16.valid=true := r16.certify_using 0x7ffff7ffffffffffffffffbffbf72cdfbf3effffffffdfffffaf76fde2f7efefdfbf1ed8fbfbf58fcb317e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r16.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r17 : Key := ⟨190,3,2,0,1,
  #[0x1ef7f9fbb7580,0x1efefffff4075,0x1ff7fbf603fbb,0x1ffffbfffffff,0x1bff80fbff7cf,0x1ffffffff7fff,0x1fffffffff7ff],
  #[0x1ef7f9fbb7580,0x1fffffff7ffff,0x1ffff7fffffff,0x1bfffef9fbf80,0x1ffffffffdfff,0x1ff77ff7fbf00,0x1ebefefffff00]⟩
private theorem c17 : r17.valid=true := r17.certify_using 0x7ffff7ffffffffffffffffbffbf72cdfbf3effffffffdfffffaf76fde2f7efefdfbf1ed8fbfbf58fcb317e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r17.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r18 : Key := ⟨193,1,2,0,3,
  #[0x1ffffffffffff,0xfe2ff7ffdfb7,0x17efff637ff9f,0xfeefffffffb7,0x2fbf7effffd7,0xbffffeffffd7,0x1fefffe7fff9f],
  #[0x1ffffffffffff,0xfffe7fffdf7f,0x1fefffff79eff,0xfffff7b61fbf,0x1ffff6ef6ffff,0x1ff3f7effd677,0x16efe2ff7ffdf]⟩
private theorem c18 : r18.valid=true := r18.certify_using 0x45d73ffeffffffb1fbb7ff5fffffffdfffffff3fff8b77efffff7fffffffffeffffffffffec45ff8bfffff 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r18.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r19 : Key := ⟨196,1,2,0,3,
  #[0x1ffffffffffff,0x1ffaf7ef63ff7,0xfffe277fdfbf,0x1fefe7ff7fff7,0x13efffff7d65f,0xfffffff6dfdf,0x1ffff7effdebf],
  #[0x1ffffffffffff,0x1ff7efffebf7f,0x1fffeefbfbeff,0x1ffee2fbf3eff,0x1efffeffefe7f,0x1bf7efff6377f,0x1efffaf7ed67f]⟩
private theorem c19 : r19.valid=true := r19.certify_using 0x5bdfbfffffffffe7fff7ffdffffff363efffbf7fffbdf7fffff8bfffddfbf45ffdffffafdeee7ffebfffff 2
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r19.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r20 : Key := ⟨200,1,0,2,3,
  #[0x1fffebffe76ff,0x16fafbf36ff7f,0x1af3e777fb7ff,0x1ffffffffffff,0x13f6fe7bf5eff,0x1ffffffffffff,0x1ffffffffffff],
  #[0x1fffebffe76ff,0x1ffffffffffff,0x1ffffffffffff,0x1af7ebfff3777,0x1ffffffffffff,0x1efffaf3e775f,0x1ff6fafbf36bf]⟩
private theorem c20 : r20.valid=true := r20.certify_using 0x7ffffffffffffffffffffffffd9f7fafdebeffffffffffffff63e7ef7fbfedbbe7f79bfffadcfffaffffff 2
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r20.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r21 : Key := ⟨203,0,3,1,2,
  #[0x1ffffffffffff,0x1ffaf7ef63ff7,0xfffe277fdfbf,0x1fefe7ff7fff7,0x13efffff7d65f,0xfffffff6dfdf,0x1ffff7effdebf],
  #[0x1ffffffffffff,0x1ff7efffebf7f,0x1fffeefbfbeff,0x1ffee2fbf3eff,0x1efffeffefe7f,0x1bf7efff6377f,0x1efffaf7ed67f]⟩
private theorem c21 : r21.valid=true := r21.certify_using 0x7fbd7cb7fbffcb7fffdbbf7fedff7ffdfffff7c59fff7fffffefdfebfffffff1ffffbffffefefdfeeffbff 2
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r21.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r22 : Key := ⟨205,0,1,2,3,
  #[0x1fffebffe76ff,0x1ffffffffffff,0x1ffffffffffff,0x1af7ebfff3777,0x1ffffffffffff,0x1efffaf3e775f,0x1ff6fafbf36bf],
  #[0x1fffebffe76ff,0x16fafbf36ff7f,0x1af3e777fb7ff,0x1ffffffffffff,0x13f6fe7bf5eff,0x1ffffffffffff,0x1ffffffffffff]⟩
private theorem c22 : r22.valid=true := r22.certify_using 0x6b8beffddfefffede6c7fefbfffffffffffff17ffff9fabfbffffffffffffffffffffffffe7ebff6ffffff 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r22.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r23 : Key := ⟨206,0,3,1,2,
  #[0x1ffffffffffff,0xfe2ff7ffdfb7,0x17efff637ff9f,0xfeefffffffb7,0x2fbf7effffd7,0xbffffeffffd7,0x1fefffe7fff9f],
  #[0x1ffffffffffff,0xfffe7fffdf7f,0x1fefffff79eff,0xfffff7b61fbf,0x1ffff6ef6ffff,0x1ff3f7effd677,0x16efe2ff7ffdf]⟩
private theorem c23 : r23.valid=true := r23.certify_using 0x7ffffffffff7fffffffffffee5bbff7dfbf7fffffffffffdfdfedf8b7ffdfef16fcfff7ffe7ebd76e7dbff 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r23.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def keys2 : List Key := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23]

private theorem certified : (keys2.all Key.valid) = true := by
  simp only [keys2,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,Bool.true_and]

theorem valid2 (r : Key) (mem : r ∈ keys2) : r.valid = true :=
  List.all_eq_true.1 certified r mem

end Seven.BetaChart
