module

public import Draft.Parts.Obst.Second

@[expose] public section

/-!
# Chains with a β end and the tournament `second`

For a chain `FB z k A x y` the set of label triples `(f x, f y, f z)` over the maps `f` of A to `second`
contains one of finitely many sets (bit masks `fbF`, `fbT`, the minimal sets of the closure). The masks are
closed under the constructors, and for every set of `fbF`, every set of `fbT` and each direction of an arc
between the two β vertices there are triples with the same ends and labels of the β vertices joined by an arc
of `second` (`t_neck`). Hence a necklace has a map to `second` (`neck_map`).
-/
namespace Seven.Obst
open Seven

def bit3 (m : ℕ) (p q r : Fin 7) : Bool := Nat.testBit m (49 * p.val + 7 * q.val + r.val)

def fbF : List ℕ := [17568510123288979128626779783913412036978615661739280697093760462659086212374645381423102732020484608,
  135592390290649913913598870823143804463593102186775035880761789726149412221989818481969634173331172277,
  97135133145195844546460287130907808781368344407770522194936029088158089578135658491313548999406910387,
  4391657142616048860628616160899035556697377817628602327100004239216984456617511421784155037821469696,
  139984029633264418841225598025799440787744852677897257103999184605912794408289497419084680540798320563,
  76062733820538935397674986939941095174906560265391239069534905290597612511965794220277758222285406133]
def fbT : List ℕ := [8849978549024256860061545457752973618903410242922172729591393820446780278789317325970682240794122780784,
  8818994940662947669811611676282018266499808693189419799335268610335213868561795054140113850121683372670]
def fbam : Bool → List ℕ
  | true => fbT
  | false => fbF

theorem t_beta : ∃ m ∈ fbF, ∀ p q r : Fin 7, bit3 m p q r = true → sT p r = true ∧ sT r q = true := by
  decide +kernel
theorem t_square3 : ∀ m ∈ fbF, ∀ s : Bool, ∃ m' ∈ fbT, ∀ p q r : Fin 7, bit3 m' p q r = true →
    ∃ a a' : Fin 7, bit3 m a a' r = true ∧ sqC s a a' p q = true := by decide +kernel
theorem t_join3 : ∀ m ∈ fbT, ∃ m' ∈ fbF, ∀ p q r : Fin 7, bit3 m' p q r = true →
    ∃ a a' : Fin 7, bit3 m a a' r = true ∧ sT a p = true ∧ sT q a' = true := by decide +kernel
theorem t_swap3 : ∀ k : Bool, ∀ m ∈ fbam k, ∃ m' ∈ fbam k, ∀ p q r : Fin 7, bit3 m' p q r = true →
    bit3 m q p r = true := by decide +kernel
theorem t_neck : ∀ m ∈ fbF, ∀ m' ∈ fbT, ∀ d : Bool, ∃ p q r r' : Fin 7, bit3 m p q r = true ∧
    bit3 m' p q r' = true ∧ (if d then sT r r' else sT r' r) = true := by decide +kernel

variable {V : Type*} [DecidableEq V]

def Real3 (z : V) (A : Finset (V × V)) (x y : V) (m : ℕ) : Prop :=
  ∀ p q r : Fin 7, bit3 m p q r = true → ∃ f : V → Fin 7, SMap A f ∧ f x = p ∧ f y = q ∧ f z = r

theorem FB.mid_mem {z : V} {k A x y} (h : FB z k A x y) : z ∈ supp A := by
  obtain ⟨-, -, u, -, hu, -⟩ := h.mid
  exact right_mem_supp hu

theorem fb_real {z : V} {k : Bool} {A : Finset (V × V)} {x y : V} (h : FB z k A x y) :
    ∃ m ∈ fbam k, Real3 z A x y m := by
  induction h with
  | @beta x y h =>
    obtain ⟨m, hm, H⟩ := t_beta
    have xy : x ≠ y := by rintro rfl; simp at h
    have xz : x ≠ z := by rintro rfl; simp at h
    have yz : y ≠ z := by rintro rfl; simp at h
    refine ⟨m, hm, fun p q r hpq => ?_⟩
    obtain ⟨c1, c2⟩ := H p q r hpq
    let f : V → Fin 7 := fun v => if v = x then p else if v = y then q else r
    have fx : f x = p := ite_eq_left rfl
    have fy : f y = q := by simp only [f]; split_ifs <;> first | rfl | simp_all
    have fz : f z = r := by simp only [f]; split_ifs <;> first | rfl | simp_all
    refine ⟨f, ?_, fx, fy, fz⟩
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp only [fx, fz]; exact sT_iff.1 c1
    · simp only [fz, fy]; exact sT_iff.1 c2
  | @square s C a a' b b' hC hb hb' hn ih =>
    obtain ⟨m, hm, R⟩ := ih
    obtain ⟨m', hm', H⟩ := t_square3 m hm s
    refine ⟨m', hm', fun p q r hpq => ?_⟩
    obtain ⟨u, u', huu, c⟩ := H p q r hpq
    obtain ⟨f, hf, fa, fa', fz⟩ := R u u' r huu
    obtain ⟨hg, gb, gb', gC⟩ := two_new hf hb hb' hn p q
    have ga := gC a hC.mem.1
    have ga' := gC a' hC.mem.2
    have gz := gC z hC.mid_mem
    rw [fa] at ga
    rw [fa'] at ga'
    rw [fz] at gz
    refine ⟨_, hg.union ?_, gb, gb', gz⟩
    intro e he
    cases s
    · have c : (sT p u && sT q u && sT p u' && sT q u') = true := c
      simp only [Bool.and_eq_true] at c
      have he : e ∈ ({(b, a), (b', a), (b, a'), (b', a')} : Finset (V × V)) := he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp only [gb, ga]; exact sT_iff.1 c.1.1.1
      · simp only [gb', ga]; exact sT_iff.1 c.1.1.2
      · simp only [gb, ga']; exact sT_iff.1 c.1.2
      · simp only [gb', ga']; exact sT_iff.1 c.2
    · have c : (sT u p && sT u q && sT u' p && sT u' q) = true := c
      simp only [Bool.and_eq_true] at c
      have he : e ∈ ({(a, b), (a, b'), (a', b), (a', b')} : Finset (V × V)) := he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp only [gb, ga]; exact sT_iff.1 c.1.1.1
      · simp only [gb', ga]; exact sT_iff.1 c.1.1.2
      · simp only [gb, ga']; exact sT_iff.1 c.1.2
      · simp only [gb', ga']; exact sT_iff.1 c.2
  | @join C x x' y y' hC hy hy' hn ih =>
    obtain ⟨m, hm, R⟩ := ih
    obtain ⟨m', hm', H⟩ := t_join3 m hm
    refine ⟨m', hm', fun p q r hpq => ?_⟩
    obtain ⟨u, u', huu, c1, c2⟩ := H p q r hpq
    obtain ⟨f, hf, fx, fx', fz⟩ := R u u' r huu
    obtain ⟨hg, gy, gy', gC⟩ := two_new hf hy hy' hn p q
    have gx := gC x hC.mem.1
    have gx' := gC x' hC.mem.2
    have gz := gC z hC.mid_mem
    rw [fx] at gx
    rw [fx'] at gx'
    rw [fz] at gz
    refine ⟨_, hg.union ?_, gy, gy', gz⟩
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp only [gx, gy]; exact sT_iff.1 c1
    · simp only [gy', gx']; exact sT_iff.1 c2
  | @swap k A x y _ ih =>
    obtain ⟨m, hm, R⟩ := ih
    obtain ⟨m', hm', H⟩ := t_swap3 k m hm
    refine ⟨m', hm', fun p q r hpq => ?_⟩
    obtain ⟨f, hf, fx, fy, fz⟩ := R q p r (H p q r hpq)
    exact ⟨f, hf, fy, fx, fz⟩

/-- a necklace has a map to `second` -/
theorem neck_map {P Q : Finset (V × V)} {x y z z' : V} (hP : FB z false P x y) (hQ : FB z' true Q x y)
    (d : supp P ∩ supp Q = {x, y}) (dir : Bool) :
    ∃ f : V → Fin 7, SMap (P ∪ Q) f ∧ (if dir then second (f z) (f z') else second (f z') (f z)) := by
  obtain ⟨mP, hmP, RP⟩ := fb_real hP
  obtain ⟨mQ, hmQ, RQ⟩ := fb_real hQ
  obtain ⟨p, q, r, r', h1, h2, h3⟩ := t_neck mP hmP mQ hmQ dir
  obtain ⟨fP, hfP, px, py, pz⟩ := RP p q r h1
  obtain ⟨fQ, hfQ, qx, qy, qz⟩ := RQ p q r' h2
  have agree : ∀ v ∈ supp P, v ∈ supp Q → fP v = fQ v := by
    intro v ha hb
    have : v ∈ supp P ∩ supp Q := Finset.mem_inter.2 ⟨ha, hb⟩
    rw [d, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [px, qx]
    · rw [py, qy]
  refine ⟨_, hfP.glue hfQ agree, ?_⟩
  have zP : z ∈ supp P := hP.mid_mem
  have zQ : z' ∉ supp P := by
    intro k
    have : z' ∈ supp P ∩ supp Q := Finset.mem_inter.2 ⟨k, hQ.mid_mem⟩
    rw [d, Finset.mem_insert, Finset.mem_singleton] at this
    obtain ⟨n1, n2, -⟩ := hQ.mid
    rcases this with e | e
    · exact n1 e
    · exact n2 e
  simp only [ite_eq_left zP, ite_eq_right zQ, pz, qz]
  cases dir
  · have h3 : sT r' r = true := h3
    exact sT_iff.1 h3
  · have h3 : sT r r' = true := h3
    exact sT_iff.1 h3

end Seven.Obst
