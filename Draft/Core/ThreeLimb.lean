module

public import Draft.Core.LimbMasks

@[expose] public section

/-!
# Three internal sites between two pentagon hubs

The last two sites use the previously certified two-site relation. The
first site adds its spoke and the incoming edge from the first hub.
Each of the 21 oriented hub pairs indexes a dense right relation and a
spaced left relation, with the first boundary colour fixed to zero.
-/

namespace Seven.ThreeLimb
open SquareMasks
abbrev C := Fin 7

def mid (s : Fin 128) : Fin 32 := ⟨s.val/2%8+8*(s.val/32),by have := s.isLt; omega⟩

private theorem mid_signs : ∀ s : Fin 128,
    (mid s).val.testBit 0 = s.val.testBit 1 ∧ (mid s).val.testBit 1 = s.val.testBit 2 ∧
    (mid s).val.testBit 2 = s.val.testBit 3 ∧ (mid s).val.testBit 3 = s.val.testBit 5 ∧
    (mid s).val.testBit 4 = s.val.testBit 6 := by decide +kernel

def triple (p q r : C) : ℕ := p.val*49+LimbMasks.pair q r
def tripleFin (p q r : C) : Fin 343 := ⟨triple p q r,by unfold triple LimbMasks.pair; omega⟩

def labels (lib : LimbMasks.Library) (s : Fin 128) (a b : C) : ℕ :=
  any7 fun x => guarded (fixed s.val 0 a x)
    (Slice.copies 49 (lib.dense (mid s) x b) (near (s.val.testBit 4) x) 7)

def Fits (s : Fin 128) (a b p q r : C) := ∃ x y z : C,
  incident (s.val.testBit 0) a x ∧ incident (s.val.testBit 1) x y ∧
  incident (s.val.testBit 2) y z ∧ incident (s.val.testBit 3) z b ∧
  incident (s.val.testBit 4) x p ∧ incident (s.val.testBit 5) y q ∧ incident (s.val.testBit 6) z r

theorem labels_bit (lib : LimbMasks.Library) (s : Fin 128) (a b p q r : C) :
    (labels lib s a b).testBit (triple p q r) = true ↔ Fits s a b p q r := by
  have next (x : C) : (Slice.copies 49 (lib.dense (mid s) x b) (near (s.val.testBit 4) x) 7).testBit
      (triple p q r) = true ↔ incident (s.val.testBit 4) x p ∧ LimbMasks.FitsTwo (mid s).val x b q r := by
    have hj : LimbMasks.pair q r < 49 := (LimbMasks.pairFin q r).isLt
    rw [triple,Slice.copies_bit _ (lib.bounded (mid s) x b) hj p.isLt,Bool.and_eq_true,
      near_bit,lib.exact_mask,LimbMasks.two_bit]
  obtain ⟨h₁,h₂,h₃,h₅,h₆⟩ := mid_signs s
  simp only [labels,any7_bit,guarded_bit,fixed,near_bit,next,LimbMasks.FitsTwo,h₁,h₂,h₃,h₅,h₆,Fits]
  constructor
  · rintro ⟨x,ax,xp,y,z,xy,yz,zb,yq,zr⟩
    exact ⟨x,y,z,ax,xy,yz,zb,xp,yq,zr⟩
  · rintro ⟨x,y,z,ax,xy,yz,zb,xp,yq,zr⟩
    exact ⟨x,ax,xp,y,z,xy,yz,zb,yq,zr⟩

def low (dense : ℕ) := dense % 2^49
def spread (dense : ℕ) := Slice.copies 343 1 (low dense) 49

private theorem copied_product (w n x D : ℕ) :
    Slice.copies w 1 D n * x = Slice.copies w x D n := by
  induction n with
  | zero => simp [Slice.copies]
  | succ n ih =>
    rw [Slice.copies_succ,Slice.copies_succ]
    cases D.testBit n <;> simp [add_mul,ih]

theorem product_bit {left right : ℕ} (bound : right < 2^343) (i : Fin 49) (j : Fin 343) :
    (spread left * right).testBit (i.val*343+j.val) = (left.testBit i.val && right.testBit j.val) := by
  rw [spread,copied_product,Slice.copies_bit _ bound j.isLt i.isLt,low,Nat.testBit_mod_two_pow]
  simp [i.isLt]

def hub (a : C) (d : Fin 3) : C := a + ![1,2,4] d
theorem hub_arc : ∀ (a : C) (d : Fin 3), paley a (hub a d) := by decide +kernel

def hubIdx (a : C) (d : Fin 3) := 3*a.val+d.val

def checkRow (lib : LimbMasks.Library) (s : Fin 128) (ds ws : Array ℕ) : Bool :=
  (List.finRange 7).all fun a => (List.finRange 3).all fun d =>
    let m := ds[hubIdx a d]?.getD 0
    m == labels lib s a (hub a d) && decide (m < 2^343) && ws[hubIdx a d]?.getD 0 == spread m

structure Library where
  dense : Fin 128 → C → Fin 3 → ℕ
  wide : Fin 128 → C → Fin 3 → ℕ
  correct : ∀ s a d p q r, (dense s a d).testBit (triple p q r) = true ↔ Fits s a (hub a d) p q r
  width : ∀ s a d, dense s a d < 2^343
  spaced : ∀ s a d, wide s a d = spread (dense s a d)

def ofRows (lib : LimbMasks.Library) (D W : Fin 128 → Array ℕ)
    (rows : ∀ s, checkRow lib s (D s) (W s) = true) : Library := by
  have eq (s : Fin 128) (a : C) (d : Fin 3) :
      (D s)[hubIdx a d]?.getD 0 = labels lib s a (hub a d) ∧ (D s)[hubIdx a d]?.getD 0 < 2^343 ∧
        (W s)[hubIdx a d]?.getD 0 = spread ((D s)[hubIdx a d]?.getD 0) := by
    have yes := List.all_eq_true.1 (List.all_eq_true.1 (rows s) a (List.mem_finRange _)) d (List.mem_finRange _)
    simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using yes
  refine ⟨fun s a d => (D s)[hubIdx a d]?.getD 0,fun s a d => (W s)[hubIdx a d]?.getD 0,
    ?_,fun s a d => (eq s a d).2.1,fun s a d => (eq s a d).2.2⟩
  intro s a d p q r
  rw [(eq s a d).1,labels_bit]

end Seven.ThreeLimb
