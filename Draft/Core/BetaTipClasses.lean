module

public import Draft.Core.BetaCheckFast
public import Draft.Core.BetaTipWitness

@[expose] public section

set_option Elab.async false

/-!
# Five common boundaries for the identified beta tips

The pair of seven-entry arrays records a set of colour pairs at each possible
boundary label on both sides of the square. The one-tip and two-tip witnesses
can be used for every square containing these sets.
-/

namespace Seven.BetaChart
open SquareMasks

def Key.extendsTipMasks (e basis : Key) : Prop :=
  ∀ v : Fin 7, basis.lhs v &&& e.lhs v = basis.lhs v ∧
    basis.rhs v &&& e.rhs v = basis.rhs v

instance (e basis : Key) : Decidable (e.extendsTipMasks basis) := by
  unfold Key.extendsTipMasks
  infer_instance

private theorem increase {a b m : Nat} (contained : a &&& b = a)
    (hit : a &&& m ≠ 0) : b &&& m ≠ 0 := by
  intro zero
  apply hit
  calc a &&& m = (a &&& b) &&& m := congrArg (fun k => k &&& m) contained.symm
    _ = a &&& (b &&& m) := Nat.and_assoc ..
    _ = 0 := (congrArg (fun k => a &&& k) zero).trans (Nat.and_zero _)

theorem Key.tipContacts_mono {basis e : Key} {p q : Bool} (contained : e.extendsTipMasks basis)
    (tips : basis.tipContacts p q) : e.tipContacts p q := by
  constructor
  · intro left first x a
    obtain ⟨z,w,adj,hit⟩ := tips.1 left first x a
    refine ⟨z,w,adj,?_⟩
    cases left
    · exact increase (contained (sel first z w)).1 hit
    · exact increase (contained (sel first z w)).2 hit
  · intro swapped
    obtain ⟨w,hit⟩ := tips.2 swapped
    refine ⟨w,?_⟩
    cases swapped
    · exact increase (contained w).1 hit
    · exact increase (contained w).2 hit

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def basis0 : Key := ⟨0,0,1,2,3,
  #[0x1092403021000,0x2a23e6180014,0x2a2286002f12,0x89b4001c1212,0x2a20061da406,0x158042a022614,0x62a3c61006],
  #[0x1092403021000,0x62a3c6100600,0x2a1206542d00,0xdbc46141200,0x3a2224998400,0x15e2422228600,0x282a23e61800]⟩

private theorem tips0 (p q : Bool) : basis0.tipContacts p q := by
  cases p <;> cases q
  · exact basis0.tipWitness false false 0x81001000300001004081408008000540008015408081001000300001004081408008000540008015408 (by decide +kernel)
  · exact basis0.tipWitness false true 0xc30810810440c10811030814080c80c35c30c80d74080810810440c10811030814080c80c35830c80d6408 (by decide +kernel)
  · exact basis0.tipWitness true false 0x4130840821530840831130840804804154104805540825224955261525a49224950a04a04154104a05550a (by decide +kernel)
  · exact basis0.tipWitness true true 0x4164a29455428a51454a2993ca04a04158104a0563ca40828821428840854a2883c80480415810480563c8 (by decide +kernel)

private def basis1 : Key := ⟨0,0,1,2,3,
  #[0xaa668e1a3400,0x766a4e321600,0xae9e0e360c00,0x28a420161600,0xae6e24f09400,0x180626061600,0x22622561200],
  #[0xaa668e1a3400,0x262a46320000,0x2e0e06200c00,0xe8a42016b616,0x2e2804309400,0x1806ae861e16,0x276625e1216]⟩

private theorem tips1 (p q : Bool) : basis1.tipContacts p q := by
  cases p <;> cases q
  · exact basis1.tipWitness false false 0x810010000c000100308144c00c00054000c01544c0810010000c0001003081408008000540008015408 (by decide +kernel)
  · exact basis1.tipWitness false true 0xc10810810440c10811030814080c80c36030c80d84080810810440c10811030813c80480415810480563c8 (by decide +kernel)
  · exact basis1.tipWitness true false 0x8100100068000100408150a00a00054000a01550a081001000280001004081408008000540008015408 (by decide +kernel)
  · exact basis1.tipWitness true true 0x410810810446010811040813ca04a04160104a0583ca0810810446010811040813c80480415810480563c8 (by decide +kernel)

private def basis2 : Key := ⟨0,0,1,2,3,
  #[0x7ebeb6fe76ff,0x2faf36363f57,0x2e2e277f97b7,0x2efe7f3757f7,0x13e2fe637561f,0xff6f3636d7df,0x1ae2f3ef75ebf],
  #[0x7ebeb6fe76ff,0x2f3ef77ebf57,0x13e2ee7bfbeb7,0x2f6e2f3f1677,0x16fafe63efe1f,0x1af6e2636375f,0x1ae2faf36163f]⟩

private theorem tips2 (p q : Bool) : basis2.tipContacts p q := by
  cases p <;> cases q
  · exact basis2.tipWitness false false 0xc30810810440c10811030813870c70c35430c70d53870810810440c10811030813870c70c35430c70d5387 (by decide +kernel)
  · exact basis2.tipWitness false true 0x1430060000c00050030c83870070005800070163871430060000c00050030c9387007000600007018387 (by decide +kernel)
  · exact basis2.tipWitness true false 0x81001000280001004081449009000540009015449081001000300001004081408008000540008015408 (by decide +kernel)
  · exact basis2.tipWitness true true 0x430810810440c10811030813870470415410470553870810810440c10811030813870c70c35430c70d5387 (by decide +kernel)

private def basis3 : Key := ⟨0,0,1,2,3,
  #[0xfefa3ef44696,0xfc2f26179696,0x2aff62365716,0xae6e367f1616,0xe263ef71f16,0xaeae2e367716,0x3e6fae361696],
  #[0xfefa3ef44696,0x6fae3636961e,0x2e3e677616d6,0xff2f3626121e,0x13e2e26b65e36,0x12e2c2ef75236,0x2efc272617d6]⟩

private theorem tips3 (p q : Bool) : basis3.tipContacts p q := by
  cases p <;> cases q
  · exact basis3.tipWitness false false 0x810010000c00010030814080080005400080154080810010000c00010030813c80080005400080153c8 (by decide +kernel)
  · exact basis3.tipWitness false true 0x810010000c00010030813870070006000070183870810010000c0001003081387007000580007016387 (by decide +kernel)
  · exact basis3.tipWitness true false 0x41081081044281081104081408048041541048055408081081044281081104081449049041541049055449 (by decide +kernel)
  · exact basis3.tipWitness true true 0xc11430c61460c31851430c83870c70c35430c70d53871430c61460c31851430c8387047041541047055387 (by decide +kernel)

private def basis4 : Key := ⟨0,0,1,2,3,
  #[0xfefb7ef5cf96,0x1fffffff7d67f,0x1ffff7ff63fff,0x1ffbf762ffaff,0x1fffe2fffdfff,0x17e2cfff7fbff,0x2ffdf7eedfff],
  #[0xfefb7ef5cf96,0x1fdffeedfbf96,0xfbffebffff16,0x1ffffbfffff96,0x1def7ffffbf16,0x1ffffffff7f96,0x1fffffffff796]⟩

private theorem tips4 (p q : Bool) : basis4.tipContacts p q := by
  cases p <;> cases q
  · exact basis4.tipWitness false false 0x810010000c00010030813c80080005400080153c80810010000c0001003081408008000540008015408 (by decide +kernel)
  · exact basis4.tipWitness false true 0x810010000c00010030813870070005400070153870810010000c0001003081387007000540007015387 (by decide +kernel)
  · exact basis4.tipWitness true false 0x41081081044281081104081408048041541048055408081081044281081104081408048041541048055408 (by decide +kernel)
  · exact basis4.tipWitness true true 0x810010000c00010030813870070005400070153870810010000c0001003081387007000540007015387 (by decide +kernel)

def tipTemplate : Fin 5 → Key := ![basis0,basis1,basis2,basis3,basis4]

private theorem templates (g : Fin 5) (p q : Bool) : (tipTemplate g).tipContacts p q := by
  fin_cases g
  · exact tips0 p q
  · exact tips1 p q
  · exact tips2 p q
  · exact tips3 p q
  · exact tips4 p q

theorem Key.certify_using (e : Key) (mask : Nat) (g : Fin 5)
    (num : (squareMask e.o.val == mask)=true) (names : [e.i,e.j,e.k,e.l].Nodup)
    (read : ∀ v : Fin 7, e.lhs v = squarePair mask e.i e.j e.k 0 v ∧
      e.rhs v = squarePair mask e.i e.j e.k v 0)
    (covers : ∀ v, covered (e.lhs v)=true)
    (contains : e.extendsTipMasks (tipTemplate g)) : e.valid = true := by
  have tips (p q : Bool) := Key.tipContacts_mono contains (templates g p q)
  exact e.certify mask num names read covers
    (tips false false) (tips false true) (tips true false) (tips true true)

end Seven.BetaChart
