module

public import Draft.Core.BetaTipClasses
public import Draft.Core.SquareMaskPhysical

@[expose] public section

set_option Elab.async false

/-!
# Beta-patch certificates, group 4 of 4

Each square realizes one of five common templates for its identified tips.
-/

namespace Seven.BetaChart

set_option maxRecDepth 8000
set_option maxHeartbeats 0
set_option exponentiation.threshold 343

private def r0 : Key := ⟨212,0,1,2,3,
  #[0x1ef7f9fbb7580,0x1fffffff7ffff,0x1ffff7fffffff,0x1bfffef9fbf80,0x1ffffffffdfff,0x1ff77ff7fbf00,0x1ebefefffff00],
  #[0x1ef7f9fbb7580,0x1efefffff4075,0x1ff7fbf603fbb,0x1ffffbfffffff,0x1bff80fbff7cf,0x1ffffffff7fff,0x1fffffffff7ff]⟩
private theorem c0 : r0.valid=true := r0.certify_using 0x4fbfeeffafe5bbf5dddffef2dffffeeffff967efffbbfbf0b7fbfffffefe59fffffffffe2dffffffffff96 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r0.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r1 : Key := ⟨212,2,3,0,1,
  #[0x1ffffffffff96,0xffffffffff16,0x1feffffffbf96,0xfdfff77f7e16,0x1ffffeeffff96,0x1dfaeeefff796,0x13effbbfebf96],
  #[0x1ffffffffff96,0xffbbfebfd61f,0xeefff7f62fd7,0xfffff63ffff7,0x17e7e2efdffb7,0x1fe2ffeffffdf,0x2effffffffbf]⟩
private theorem c1 : r1.valid=true := r1.certify_using 0x4fbfeeffafe5bbf5dddffef2dffffeeffff967efffbbfbf0b7fbfffffefe59fffffffffe2dffffffffff96 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r1.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r2 : Key := ⟨215,1,0,2,3,
  #[0x1eb76ef9ebe7e,0x1feffff3fffff,0x1affffeffffff,0x1f8b76fdfbf7e,0xff6fffffffff,0x5bf7efd7bf7e,0x1fbf7e2df9f7e],
  #[0x1eb76ef9ebe7e,0x1f7eacfbf3efd,0x1efdfaf7eec7b,0x1fffffffef77f,0x1bf7efdf8b76f,0x1ffffaffffeff,0x1fffeffff3fff]⟩
private theorem c2 : r2.valid=true := r2.certify_using 0x7ffffffffde5bfffffffeff2ddef7ffffbf16ffffdfffffcb3efffaffffc5bfbffddbf7f2cfefb7ef5cf96 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r2.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r3 : Key := ⟨215,2,3,0,1,
  #[0xfefb7ef5cf96,0x1fdffeedfbf96,0xfbffebffff16,0x1ffffbfffff96,0x1def7ffffbf16,0x1ffffffff7f96,0x1fffffffff796],
  #[0xfefb7ef5cf96,0x1fffffff7d67f,0x1ffff7ff63fff,0x1ffbf762ffaff,0x1fffe2fffdfff,0x17e2cfff7fbff,0x2ffdf7eedfff]⟩
private theorem c3 : r3.valid=true := r3.certify_using 0x7ffffffffde5bfffffffeff2ddef7ffffbf16ffffdfffffcb3efffaffffc5bfbffddbf7f2cfefb7ef5cf96 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r3.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r4 : Key := ⟨216,3,2,0,1,
  #[0x1fffffffffffe,0x1ffff3ff7ffbe,0x1ffff7fffd7de,0x1ffff7f7fd65e,0x1fffffff75ff6,0x1ffee2ff7ffbe,0x1bffffff61ff6],
  #[0x1fffffffffffe,0x1fffff63fb6df,0x2fffeffe7ff7,0x1ff6fb6ffffff,0x1fe2ebfffff3f,0x1aebfffff7fff,0x7fffff3ff7ff]⟩
private theorem c4 : r4.valid=true := r4.certify_using 0x7df6fff7bf7ebf7bdfbf7dfddf7dfffdffdfefbfbeefeff7e7dfdf77fffffbf7bffbf7fffdfffffffffffe 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r4.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r5 : Key := ⟨219,3,0,1,2,
  #[0x1fffffffffffe,0x1fffff63fb6df,0x2fffeffe7ff7,0x1ff6fb6ffffff,0x1fe2ebfffff3f,0x1aebfffff7fff,0x7fffff3ff7ff],
  #[0x1fffffffffffe,0x1ffff3ff7ffbe,0x1ffff7fffd7de,0x1ffff7f7fd65e,0x1fffffff75ff6,0x1ffee2ff7ffbe,0x1bffffff61ff6]⟩
private theorem c5 : r5.valid=true := r5.certify_using 0x7ff7f77effbebefffbbfdfbddbff7fffefdfefbef7ffdfefe7efff7dfffbfbffddffb7fffdffffdffbfdfe 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r5.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r6 : Key := ⟨226,0,1,2,3,
  #[0x1eb76ef9ebe7e,0x1f7eacfbf3efd,0x1efdfaf7eec7b,0x1fffffffef77f,0x1bf7efdf8b76f,0x1ffffaffffeff,0x1fffeffff3fff],
  #[0x1eb76ef9ebe7e,0x1feffff3fffff,0x1affffeffffff,0x1f8b76fdfbf7e,0xff6fffffffff,0x5bf7efd7bf7e,0x1fbf7e2df9f7e]⟩
private theorem c6 : r6.valid=true := r6.certify_using 0x315efffbbfffff8b9f77fdffff7fefdfbffefe7fffc5efd7ffff7ff7fbf7efefbfbffffdfab2c7fc5ffffe 1
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r6.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r7 : Key := ⟨226,3,2,0,1,
  #[0xfefb7ef5cf96,0x1fffffff7d67f,0x1ffff7ff63fff,0x1ffbf762ffaff,0x1fffe2fffdfff,0x17e2cfff7fbff,0x2ffdf7eedfff],
  #[0xfefb7ef5cf96,0x1fdffeedfbf96,0xfbffebffff16,0x1ffffbfffff96,0x1def7ffffbf16,0x1ffffffff7f96,0x1fffffffff796]⟩
private theorem c7 : r7.valid=true := r7.certify_using 0x315efffbbfffff8b9f77fdffff7fefdfbffefe7fffc5efd7ffff7ff7fbf7efefbfbffffdfab2c7fc5ffffe 4
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r7.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r8 : Key := ⟨228,2,1,0,3,
  #[0x1fffffffffffe,0x1fffff63fb6df,0x2fffeffe7ff7,0x1ff6fb6ffffff,0x1fe2ebfffff3f,0x1aebfffff7fff,0x7fffff3ff7ff],
  #[0x1fffffffffffe,0x1ffff3ff7ffbe,0x1ffff7fffd7de,0x1ffff7f7fd65e,0x1fffffff75ff6,0x1ffee2ff7ffbe,0x1bffffff61ff6]⟩
private theorem c8 : r8.valid=true := r8.certify_using 0x3bffffaffffbddcfffffffffb6f3effffdeffff3fff5ffffddbff9defbfffffe7fef6dfdffffffbfff77fe 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r8.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r9 : Key := ⟨235,1,0,2,3,
  #[0x1ef7f9fbb7580,0x1efefffff4075,0x1ff7fbf603fbb,0x1ffffbfffffff,0x1bff80fbff7cf,0x1ffffffff7fff,0x1fffffffff7ff],
  #[0x1ef7f9fbb7580,0x1fffffff7ffff,0x1ffff7fffffff,0x1bfffef9fbf80,0x1ffffffffdfff,0x1ff77ff7fbf00,0x1ebefefffff00]⟩
private theorem c9 : r9.valid=true := r9.certify_using 0x3e3efffbffffffdebf5ffdffff8fcfc5bffef6fffff6efdffb7b1fff3bf7ed67efb5fff5fbfbf7ffdffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r9.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r10 : Key := ⟨235,3,2,0,1,
  #[0x1ffffffffff96,0xffbbfebfd61f,0xeefff7f62fd7,0xfffff63ffff7,0x17e7e2efdffb7,0x1fe2ffeffffdf,0x2effffffffbf],
  #[0x1ffffffffff96,0xffffffffff16,0x1feffffffbf96,0xfdfff77f7e16,0x1ffffeeffff96,0x1dfaeeefff796,0x13effbbfebf96]⟩
private theorem c10 : r10.valid=true := r10.certify_using 0x3e3efffbffffffdebf5ffdffff8fcfc5bffef6fffff6efdffb7b1fff3bf7ed67efb5fff5fbfbf7ffdffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r10.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r11 : Key := ⟨237,2,3,0,1,
  #[0x1fffffffffffe,0x1fffff63fb6df,0x2fffeffe7ff7,0x1ff6fb6ffffff,0x1fe2ebfffff3f,0x1aebfffff7fff,0x7fffff3ff7ff],
  #[0x1fffffffffffe,0x1ffff3ff7ffbe,0x1ffff7fffd7de,0x1ffff7f7fd65e,0x1fffffff75ff6,0x1ffee2ff7ffbe,0x1bffffff61ff6]⟩
private theorem c11 : r11.valid=true := r11.certify_using 0x1fffffcffdfff5d7ffffefffffe2ebfffff3fffb7db7fffff8bfffbff9ffdfffffec7f6dbffffffffffffe 3
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r11.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r12 : Key := ⟨240,0,1,2,3,
  #[0x1ddfffbfffffe,0x1fffffffedfff,0x1fffefff7ffff,0x1fff7ffffffff,0x1ffff7ffffeff,0x1fbffffffffff,0x1ffffffdfffff],
  #[0x1ddfffbfffffe,0x1ffffdfffffff,0x1fffffffffdff,0x1fffeffffffbf,0x1fffffffbffff,0x1fffffffefff7,0x1fffffffffedf]⟩
private theorem c12 : r12.valid=true := r12.certify_using 0x7ffffff7ffffff7ffffffffffffff7ffffefffffbffffffffffffbffdffffffffffffdbfffddfffbfffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r12.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r13 : Key := ⟨240,2,3,0,1,
  #[0x1ddfffbfffffe,0x1fffffffedfff,0x1fffefff7ffff,0x1fff7ffffffff,0x1ffff7ffffeff,0x1fbffffffffff,0x1ffffffdfffff],
  #[0x1ddfffbfffffe,0x1ffffdfffffff,0x1fffffffffdff,0x1fffeffffffbf,0x1fffffffbffff,0x1fffffffefff7,0x1fffffffffedf]⟩
private theorem c13 : r13.valid=true := r13.certify_using 0x7ffffff7ffffff7ffffffffffffff7ffffefffffbffffffffffffbffdffffffffffffdbfffddfffbfffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r13.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r14 : Key := ⟨241,0,1,2,3,
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16],
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe]⟩
private theorem c14 : r14.valid=true := r14.certify_using 0x57ff7ffffbe03fb7ffffbf701fffffffffffffffdf9f7ffc07fffffffffffffffffffffffffbf3efddaf00 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r14.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r15 : Key := ⟨242,1,2,0,3,
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe],
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16]⟩
private theorem c15 : r15.valid=true := r15.certify_using 0x3f7efffbffffffdfbf7ffdffffffafce2ffefefffff7efdffffb7ffff363edeff8bfffddfbfbf7ffdfff80 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r15.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r16 : Key := ⟨244,2,3,0,1,
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16],
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe]⟩
private theorem c16 : r16.valid=true := r16.certify_using 0x3fffffffffc5bfdffffff7f2c7feeffffff16fffff77fffcb6ffff9bfbfe5bfd7ffeff7d2dffffffffff96 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r16.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r17 : Key := ⟨247,0,3,1,2,
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe],
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16]⟩
private theorem c17 : r17.valid=true := r17.certify_using 0x7fbfdbbf7fe59fff7fdffbe2dffffffffff967f7ffffbd7cb7fffffffffe5bffffffffff2dfbf7efdfbf16 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r17.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r18 : Key := ⟨248,3,0,1,2,
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16],
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe]⟩
private theorem c18 : r18.valid=true := r18.certify_using 0x7fffff7fffffbeffffffffffdbb5efdfbf7eeffefffffffff79f7efd7bf7ebefcfbb7efdf9f3d7cddbbd7e 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r18.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r19 : Key := ⟨251,3,2,0,1,
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe],
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16]⟩
private theorem c19 : r19.valid=true := r19.certify_using 0x3d7ebffaff7fbfdbbb7f7ddfdfffeddfbffeeefffee7e7cff7ff7fffebf7ebefffbffff9f9fbf7ffdffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r19.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r20 : Key := ⟨253,2,1,0,3,
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16],
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe]⟩
private theorem c20 : r20.valid=true := r20.certify_using 0x2fffffdfffe037ddfffffff01effefffffffffff7ff3fffc07fffffefbfffffefffffffdffffff3ff75780 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r20.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r21 : Key := ⟨254,1,0,2,3,
  #[0x1ffffffffff96,0x1ffffffff567e,0x1ffffbff63ffe,0x1ffff763e77fe,0x1fffe2ffff7fe,0x1fe2fbff7f6fe,0x2ffebfff5ffe],
  #[0x1ffffffffff96,0x1febfff7fbe96,0x1bfffe6feff96,0x1ffffeeffff96,0x7feeffffff16,0x1feffffffbf96,0xffffffffff16]⟩
private theorem c21 : r21.valid=true := r21.certify_using 0x7ffffffffffffffffffffffffbf7ef59bb7effffffffffffffbc5efdfbf5eec7df9f7efdfbbbe7ef5fbf00 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r21.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r22 : Key := ⟨255,0,1,2,3,
  #[0x17fbff7fffffe,0x1fffffffff7ff,0x1ffffffff7fff,0x1fbfeffffffff,0x1ffffbfffffff,0x1ffffffdeffff,0x1fff7fffffeff],
  #[0x17fbff7fffffe,0x1f7fffffeffff,0x1ffdeffffffff,0x1ffffffffffdf,0x1fffffdfffeff,0x1ffffffffffbf,0x1fffffffffff7]⟩
private theorem c22 : r22.valid=true := r22.certify_using 0x7ffdffffffbffffffffbdffffffffbffffffffdff7fffffffffffffffdffffffffffffefff7fbff7fffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r22.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

private def r23 : Key := ⟨255,2,3,0,1,
  #[0x17fbff7fffffe,0x1fffffffff7ff,0x1ffffffff7fff,0x1fbfeffffffff,0x1ffffbfffffff,0x1ffffffdeffff,0x1fff7fffffeff],
  #[0x17fbff7fffffe,0x1f7fffffeffff,0x1ffdeffffffff,0x1ffffffffffdf,0x1fffffdfffeff,0x1ffffffffffbf,0x1fffffffffff7]⟩
private theorem c23 : r23.valid=true := r23.certify_using 0x7ffdffffffbffffffffbdffffffffbffffffffdff7fffffffffffffffdffffffffffffefff7fbff7fffffe 0
  (beq_iff_eq.mpr ((SquareValues.lookup_eq r23.o).symm.trans (by decide +kernel)))
  (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def keys3 : List Key := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23]

private theorem certified : (keys3.all Key.valid) = true := by
  simp only [keys3,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,Bool.true_and]

theorem valid3 (r : Key) (mem : r ∈ keys3) : r.valid = true :=
  List.all_eq_true.1 certified r mem

end Seven.BetaChart
