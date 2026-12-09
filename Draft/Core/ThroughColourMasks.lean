module

public import Draft.Core.LimbMasks

@[expose] public section

/-!
# Boundary colours of a pentagon with two through sites

Fix the colours at the first and fourth sites. The first three edges
now use the same two-site lookup as a theta limb. The other two edges
determine the last two boundary coordinates independently of that limb.
-/

namespace Seven.Through.Colour
open SquareMasks LimbMasks

abbrev Signs := Fin 128
abbrev Tail := Fin 4 → C

def limb (s : Signs) : Fin 32 :=
  ⟨(1 + 6*(s.val%2) + 8*(s.val/4%2) + 16*(s.val/8%2))%32, Nat.mod_lt _ (by decide)⟩

private theorem signs : ∀ s : Signs, (limb s).val.testBit 0 = true ∧
    (limb s).val.testBit 1 = s.val.testBit 0 ∧ (limb s).val.testBit 2 = s.val.testBit 0 ∧
    (limb s).val.testBit 3 = s.val.testBit 2 ∧ (limb s).val.testBit 4 = s.val.testBit 3 := by decide +kernel

def rightPair (s : Signs) (z x : C) := left (s.val.testBit 4) x &&&
  any7 fun y => guarded (fixed s.val 1 x y && (near true y).testBit z.val) (right (s.val.testBit 5) y)

theorem right_lt (s : Signs) (z x : C) : rightPair s z x < 2^49 :=
  Nat.and_le_left.trans_lt (Slice.copies_lt (near (s.val.testBit 4) x) (by decide : 127 < 2^7) 7)

theorem right_bit_iff (s : Signs) (z x p q : C) :
    (rightPair s z x).testBit (pair p q) = true ↔ incident (s.val.testBit 4) x p ∧
      ∃ y, incident (s.val.testBit 1) x y ∧ paley y z ∧ incident (s.val.testBit 5) y q := by
  simp only [rightPair,Nat.testBit_and,Bool.and_eq_true,any7_bit,guarded_bit,fixed,near_bit,
    left_bit,right_bit,incident_true,and_assoc]

def tailIdx (b : Tail) : Fin 2401 :=
  ⟨(pairFin (b 0) (b 1)).val*49 + (pairFin (b 2) (b 3)).val,by omega⟩

def mask (lib : Library) (s : Signs) (z : C) := any7 fun x => lib.scattered (limb s) z x * rightPair s z x

private theorem union_lt {k : ℕ} (f : C → ℕ) (h : ∀ u, f u < 2^k) : any7 f < 2^k := by
  unfold any7
  repeat' apply Nat.or_lt_two_pow
  all_goals apply h

theorem mask_lt (lib : Library) (s : Signs) (z : C) : mask lib s z < 2^2401 := by
  apply union_lt
  intro x
  rw [lib.paired]
  exact rectangle_lt _ _ (right_lt s z x)

structure RingFit (s : Signs) (a : Fin 5 → C) (b : Tail) : Prop where
  first : paley (a 0) (a 1)
  second : incident (s.val.testBit 0) (a 1) (a 2)
  third : incident (s.val.testBit 0) (a 2) (a 3)
  fourth : incident (s.val.testBit 1) (a 3) (a 4)
  fifth : paley (a 4) (a 0)
  port1 : incident (s.val.testBit 2) (a 1) (b 0)
  port2 : incident (s.val.testBit 3) (a 2) (b 1)
  port3 : incident (s.val.testBit 4) (a 3) (b 2)
  port4 : incident (s.val.testBit 5) (a 4) (b 3)

theorem mask_bit {lib : Library} {s : Signs} {z : C} {b : Tail}
    (hit : (mask lib s z).testBit (tailIdx b).val = true) : ∃ a, a 0 = z ∧ RingFit s a b := by
  obtain ⟨x,both⟩ := (any7_bit ..).1 hit
  rw [lib.paired] at both
  change (scatter (lib.dense (limb s) z x) * rightPair s z x).testBit
    ((pairFin (b 0) (b 1)).val*49+(pairFin (b 2) (b 3)).val) = true at both
  rw [rectangle _ _ (right_lt s z x),Bool.and_eq_true] at both
  have start := (two_bit _ z x (b 0) (b 1)).1 (lib.exact_mask _ _ _ ▸ both.1)
  obtain ⟨s₀,s₁,s₂,s₃,s₄⟩ := signs s
  simp only [FitsTwo,s₀,s₁,s₂,s₃,s₄,incident_true] at start
  obtain ⟨u,v,zu,uv,vx,up,vq⟩ := start
  obtain ⟨xp,y,xy,yz,yq⟩ := (right_bit_iff s z x (b 2) (b 3)).1 both.2
  exact ⟨![z,u,v,x,y],rfl,zu,uv,vx,xy,yz,up,vq,xp,yq⟩

theorem RingFit.shift {s : Signs} {a : Fin 5 → C} {b : Tail} (h : RingFit s a b) (k : C) :
    RingFit s (fun i => a i+k) (fun i => b i+k) :=
  ⟨(incident_translate true ..).2 h.first,(incident_translate ..).2 h.second,
    (incident_translate ..).2 h.third,(incident_translate ..).2 h.fourth,(incident_translate true ..).2 h.fifth,
    (incident_translate ..).2 h.port1,(incident_translate ..).2 h.port2,
    (incident_translate ..).2 h.port3,(incident_translate ..).2 h.port4⟩

def armMask (s : Signs) (z : C) :=
  any7 fun a => guarded ((near true 0).testBit a.val && fixed s.val 6 a z) (near true a)

theorem arm_bit (s : Signs) (z r : C) : (armMask s z).testBit r.val = true ↔
    ∃ a, paley 0 a ∧ incident (s.val.testBit 6) a z ∧ paley a r := by
  simp only [armMask,any7_bit,guarded_bit,Bool.and_eq_true,fixed,near_bit,incident_true,and_assoc]

def six (lib : Library) (s : Signs) :=
  any7 fun z => Slice.copies 2401 (mask lib s z) (armMask s z) 7

def five (lib : Library) (s : Signs) :=
  any7 fun z => guarded (fixed s.val 6 0 z) (mask lib s z)

def sixTail (b : Fin 6 → C) : Tail := b ∘ Fin.natAdd 2
def fiveTail (b : Fin 5 → C) : Tail := b ∘ Fin.succ

def SixFit (s : Signs) (a : Fin 5 → C) (x : C) (b : Fin 6 → C) : Prop :=
  RingFit s a (sixTail b) ∧ paley (b 0) x ∧ paley x (b 1) ∧ incident (s.val.testBit 6) x (a 0)

def FiveFit (s : Signs) (a : Fin 5 → C) (b : Fin 5 → C) : Prop :=
  RingFit s a (fiveTail b) ∧ incident (s.val.testBit 6) (b 0) (a 0)

theorem six_ext {lib : Library} {s : Signs} {b : Fin 6 → C} (normal : b 0 = 0)
    (hit : (six lib s).testBit ((b 1).val*2401+(tailIdx (sixTail b)).val) = true) : ∃ a x, SixFit s a x b := by
  obtain ⟨z,possible⟩ := (any7_bit ..).1 hit
  rw [Slice.copies_bit _ (mask_lt lib s z) (tailIdx (sixTail b)).isLt (b 1).isLt,Bool.and_eq_true] at possible
  obtain ⟨x,px,xz,xr⟩ := (arm_bit s z _).1 possible.1
  obtain ⟨a,eq,ok⟩ := mask_bit possible.2
  exact ⟨a,x,ok,normal.symm ▸ px,xr,eq.symm ▸ xz⟩

theorem five_ext {lib : Library} {s : Signs} {b : Fin 5 → C} (normal : b 0 = 0)
    (hit : (five lib s).testBit (tailIdx (fiveTail b)).val = true) : ∃ a, FiveFit s a b := by
  obtain ⟨z,possible⟩ := (any7_bit ..).1 hit
  obtain ⟨outer,ring⟩ := (guarded_bit ..).1 possible
  obtain ⟨a,eq,ok⟩ := mask_bit ring
  exact ⟨a,ok,normal.symm ▸ eq.symm ▸ (near_bit ..).1 outer⟩

end Seven.Through.Colour
