module

public import Draft.Core.LimbMasks
public import Draft.Core.BoundaryArcs
public import Draft.Core.SinglePairPlan

@[expose] public section

/-!
# Boundary masks of the five-port theta

Translate the first exterior colour to zero. The other four colours
have 2,401 assignments. For fixed hub colours, the two disjoint
long limbs contribute a rectangle on the two pairs of exterior colours.
-/

namespace Seven.Theta.FiveMasks
open LimbMasks SquareMasks NamedQuery

def ban (i j : Fin 5) : Bool := decide ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))

/-- Even when both possible diagonal pairs coincide, the endpoints of
any request passing this test are different physical vertices. -/
def apart (i j : Fin 5) : Bool := decide (i ≠ j ∧ ¬ ((i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

def exceptional (s : Fin 8) (t u : Fin 32) : Bool :=
  decide ((s = 0 ∧ t = 15 ∧ u = 15) ∨ (s = 4 ∧ t = 15 ∧ u = 15) ∨
    (s = 3 ∧ t = 16 ∧ u = 16) ∨ (s = 7 ∧ t = 16 ∧ u = 16))

abbrev Boundary := Fin 5 → C
def radix : List ℕ := [1,7,7,7,7]
def digit (b : Boundary) (j : ℕ) : ℕ := if h : j < 5 then (b ⟨j,h⟩).val else 0
def idx (b : Boundary) := Slice.enc radix (digit b)

private theorem ok {b : Boundary} (normal : b 0 = 0) : Slice.Ok radix (digit b) := by
  intro j hj
  change j < 5 at hj
  interval_cases j <;> simp [radix,digit,normal]

theorem idx_eq {b : Boundary} (normal : b 0 = 0) :
    idx b = (pairFin (b 1) (b 2)).val*49 + (pairFin (b 3) (b 4)).val := by
  simp [idx,Slice.enc,Slice.size,radix,digit,normal,pairFin,pair]
  ring

private def col (i : Fin 5) (m : ℕ) := Slice.dig radix i.val m

private theorem col_bit {b : Boundary} (normal : b 0 = 0) (i : Fin 5) (m : ℕ) :
    (col i m).testBit (idx b) = m.testBit (b i).val := by
  have eq := Slice.dig_bit (d := digit b) (j := i.val) m (ok normal) i.isLt
  simpa only [col,idx,digit,dite_eq_left i.isLt] using eq

def arcMask (i j : Fin 5) : ℕ := any7 fun a => col i (2^a.val) &&& col j (near true a)

theorem arc_bit {b : Boundary} (normal : b 0 = 0) (i j : Fin 5) :
    (arcMask i j).testBit (idx b) = true ↔ paley (b i) (b j) := by
  simp only [arcMask,any7_bit,Nat.testBit_and,Bool.and_eq_true,col_bit normal,
    Nat.testBit_two_pow,decide_eq_true_eq,near_bit]
  constructor
  · rintro ⟨c,eq,h⟩
    exact Fin.ext eq ▸ h
  · intro h
    exact ⟨b i,rfl,h⟩

def masks : BoundaryMasks (Fin 5) where
  full := Slice.ones radix
  arc := arcMask
  diff i j := arcMask i j ||| arcMask j i

structure CheckedPlan where
  moves : List (Query (Fin 5))
  allowed : ℕ
  legal : legalCheck ban 7 ∅ moves = true
  spectrum_eq : masks.plan moves = allowed
  simple : Bool
  single : simple = true → moves.all (onePair apart) = true

theorem encodes {b : Boundary} (normal : b 0 = 0) : masks.Encodes (idx b) b := by
  unfold masks idx
  exact BoundaryMasks.ofPaleyArcs radix (digit b) b arcMask (ok normal) (arc_bit normal)

def ext (lib : Library) (s : Fin 8) (t u : Fin 32) : ℕ :=
  any7 fun a => any7 fun b => guarded (one s.val a b 0) (lib.scattered t a b * lib.dense u a b)

def Fits (s : Fin 8) (t u : Fin 32) (a : Fin 7 → C) (b : Boundary) : Prop :=
  incident (s.val.testBit 0) (a 0) (a 2) ∧ incident (s.val.testBit 1) (a 2) (a 1) ∧
  incident (s.val.testBit 2) (a 2) (b 0) ∧
  incident (t.val.testBit 0) (a 0) (a 3) ∧ incident (t.val.testBit 1) (a 3) (a 4) ∧
  incident (t.val.testBit 2) (a 4) (a 1) ∧ incident (t.val.testBit 3) (a 3) (b 1) ∧
  incident (t.val.testBit 4) (a 4) (b 2) ∧
  incident (u.val.testBit 0) (a 0) (a 5) ∧ incident (u.val.testBit 1) (a 5) (a 6) ∧
  incident (u.val.testBit 2) (a 6) (a 1) ∧ incident (u.val.testBit 3) (a 5) (b 3) ∧
  incident (u.val.testBit 4) (a 6) (b 4)

theorem labels_of_hit {lib : Library} {s t u} {b : Boundary} (normal : b 0 = 0)
    (hit : (ext lib s t u).testBit (idx b) = true) : ∃ a, Fits s t u a b := by
  simp only [ext,any7_bit,guarded_bit] at hit
  obtain ⟨x,y,oneHit,both⟩ := hit
  rw [idx_eq normal,lib.paired,rectangle _ _ (lib.bounded u x y),Bool.and_eq_true] at both
  obtain ⟨a,xa,ay,ab⟩ := (one_ok ..).1 oneHit
  obtain ⟨l,r,xl,lr,ry,lp,rq⟩ := (two_bit t.val x y (b 1) (b 2)).1
    (lib.exact_mask t x y ▸ both.1)
  obtain ⟨l',r',xl',lr',ry',lp',rq'⟩ := (two_bit u.val x y (b 3) (b 4)).1
    (lib.exact_mask u x y ▸ both.2)
  exact ⟨![x,y,a,l,r,l',r'],xa,ay,normal.symm ▸ ab,xl,lr,ry,lp,rq,xl',lr',ry',lp',rq'⟩

theorem unshift {s t u} {b : Boundary} {a : Fin 7 → C}
    (fit : Fits s t u a (fun i => b i + -b 0)) : ∃ a, Fits s t u a b := by
  refine ⟨fun i => a i+b 0,?_⟩
  have inverse (i : Fin 5) : (b i + -b 0) + b 0 = b i := by simp
  unfold Fits at fit ⊢
  rcases fit with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  have move {s : Bool} {x y : C} (h : incident s x y) := (incident_translate s x y (b 0)).2 h
  have port {s : Bool} {x : C} (i : Fin 5) (h : incident s x (b i + -b 0)) :
      incident s (x+b 0) (b i) := by
    have shifted := move h
    rw [inverse i] at shifted
    exact shifted
  exact ⟨move h0,move h1,port 0 h2,move h3,move h4,move h5,
    port 1 h6,port 2 h7,move h8,move h9,move h10,port 3 h11,port 4 h12⟩

theorem real_fits {p : List (Query (Fin 5))} {lib : Library} {s t u} {b : Boundary}
    (coverage : masks.plan p &&& ext lib s t u = masks.plan p) (realizes : spectrum p b) :
    ∃ a, Fits s t u a b := by
  let shifted (i : Fin 5) := b i + -b 0
  have normal : shifted 0 = 0 := add_neg_cancel _
  have translated : spectrum p shifted := translate_spectrum realizes (-b 0)
  have hit := (masks.plan_bit (encodes normal) p).2 translated
  obtain ⟨a,fit⟩ := labels_of_hit normal (BoundaryMasks.bit_of_cover coverage hit)
  exact unshift fit

end Seven.Theta.FiveMasks
