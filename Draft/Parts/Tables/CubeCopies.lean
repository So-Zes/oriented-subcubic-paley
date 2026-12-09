module

public import Draft.Parts.Basic
public import Draft.Parts.Kernel.Bridge
public import Draft.Parts.Tables.U_Cube
public import Draft.Parts.Tables.Eight

@[expose] public section

/-!
# The orientations of the cube without map are sporadic members

Each of the 48 orientations of the table `U_Cube` without map comes with an automorphism of the cube that
maps the fourth sporadic member or its reverse onto it.  `obstr`: a copy of such an orientation in an arc set
is the arc set of an obstruction.
-/
namespace Seven.Tables.CubeCopies
open Seven Seven.Slice Seven.Tables.Eight

variable {A : Finset (ℕ × ℕ)}

/-! ## The bad orientations of the cube -/

/-- the fourth sporadic member -/
def sp4 : List (Fin 8 × Fin 8) :=
  [(1,0),(0,2),(0,4),(1,3),(5,1),(2,3),(6,2),(7,3),(4,5),(6,4),(7,5),(7,6)]

theorem sp4_mem : sp4 ∈ sporadic := by decide +kernel

/-- the automorphism of certificate `k` -/
def tau (k : ℕ) (x : Fin 8) : ℕ := (U_Cube.bad.getD k ([], 0, [])).2.2.getD x.val 0
/-- the list of certificate `k` -/
def lst (k : ℕ) : List (Fin 8 × Fin 8) := if (U_Cube.bad.getD k ([], 0, [])).2.1 = 0 then sp4 else sp4.map Prod.swap
/-- the arc of edge `i` in orientation `k` -/
def arcOf (k i : ℕ) : ℕ × ℕ :=
  bif (U_Cube.bits k).getD i false then U_Cube.E.getD i (0, 0) else ((U_Cube.E.getD i (0, 0)).2, (U_Cube.E.getD i (0, 0)).1)

/-- the check of certificate `k` -/
def certOK (k : ℕ) : Bool :=
  ((U_Cube.bits k).length == 12) && (all8 fun x => all8 fun y => !(tau k x == tau k y) || x == y) &&
    (all8 fun x => decide (tau k x < 8)) &&
    ((List.range 12).all fun i => (lst k).any fun p => (tau k p.1, tau k p.2) == arcOf k i) &&
    ((lst k).all fun p => (List.range 12).any fun i => (tau k p.1, tau k p.2) == arcOf k i)

theorem certs_ok : (List.range 48).all certOK = true := by decide +kernel

theorem certs (k : ℕ) (hk : k < 48) : (U_Cube.bits k).length = 12 ∧ (∀ x y : Fin 8, tau k x = tau k y → x = y) ∧
    (∀ x : Fin 8, tau k x < 8) ∧ (∀ i, i < 12 → ∃ p ∈ lst k, (tau k p.1, tau k p.2) = arcOf k i) ∧
    (∀ p ∈ lst k, ∃ i, i < 12 ∧ (tau k p.1, tau k p.2) = arcOf k i) := by
  have h := List.all_eq_true.1 certs_ok k (List.mem_range.2 hk)
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := by simpa only [certOK, Bool.and_eq_true] using h
  refine ⟨beq_iff_eq.1 h1, fun x y e => ?_, fun x => of_decide_eq_true (all8_iff.1 h3 x), fun i hi => ?_,
    fun p hp => ?_⟩
  · have := all8_iff.1 (all8_iff.1 h2 x) y
    rw [e, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
    exact beq_iff_eq.1 this
  · obtain ⟨p, hp, q⟩ := List.any_eq_true.1 (List.all_eq_true.1 h4 i (List.mem_range.2 hi))
    exact ⟨p, hp, beq_iff_eq.1 q⟩
  · obtain ⟨i, hi, q⟩ := List.any_eq_true.1 (List.all_eq_true.1 h5 p hp)
    exact ⟨i, List.mem_range.1 hi, beq_iff_eq.1 q⟩

theorem obstr (o : Oriented A) {g' : ℕ → ℕ} (inj : InjBelow g' 8) (cov : Covers A g' U_Cube.E)
    (full : ∀ e ∈ U_Cube.E, Nb A (g' e.1) (g' e.2)) {k : ℕ} (hk : k < 48)
    (pin : U_Cube.Pin (dirs A g' U_Cube.E) (U_Cube.bits k) 0) : Obstruction A := by
  obtain ⟨hl, tinj, tlt, c1, c2⟩ := certs k hk
  have hd : ∀ i, i < 12 → dirs A g' U_Cube.E i = (U_Cube.bits k).getD i false := fun i hi => by
    simpa using U_Cube.pin_get pin i (by rw [hl]; exact hi)
  have ge : ∀ i (hi : i < 12), U_Cube.E.getD i (0, 0) = U_Cube.E[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have key : A = arcsOf (fun x => g' (tau k x)) (lst k) := by
    ext ⟨u, w⟩
    simp only [arcsOf, List.mem_toFinset, List.mem_map, Prod.mk.injEq]
    constructor
    · intro hx
      obtain ⟨e, he, h⟩ := cov _ hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      have hi' : i < 12 := hi
      have hdi := hd i hi'
      unfold dirs at hdi
      rw [ge i hi'] at hdi
      obtain ⟨p, hp, hpe⟩ := c1 i hi'
      unfold arcOf at hpe
      rw [ge i hi'] at hpe
      refine ⟨p, hp, ?_⟩
      rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · have hb : (U_Cube.bits k).getD i false = true := hdi.symm.trans (decide_eq_true hx)
        rw [hb, Bool.cond_true] at hpe
        exact ⟨congrArg (fun q : ℕ × ℕ => g' q.1) hpe, congrArg (fun q : ℕ × ℕ => g' q.2) hpe⟩
      · have hb : (U_Cube.bits k).getD i false = false := hdi.symm.trans (decide_eq_false (o _ _ hx))
        rw [hb, Bool.cond_false] at hpe
        exact ⟨congrArg (fun q : ℕ × ℕ => g' q.1) hpe, congrArg (fun q : ℕ × ℕ => g' q.2) hpe⟩
    · rintro ⟨p, hp, h1, h2⟩
      obtain ⟨i, hi, hpe⟩ := c2 p hp
      have hdi := hd i hi
      unfold dirs at hdi
      rw [ge i hi] at hdi
      unfold arcOf at hpe
      rw [ge i hi] at hpe
      subst h1 h2
      cases hb : (U_Cube.bits k).getD i false
      · rw [hb, Bool.cond_false] at hpe
        have q : (g' (tau k p.1), g' (tau k p.2)) = (g' U_Cube.E[i].2, g' U_Cube.E[i].1) :=
          congrArg (fun q : ℕ × ℕ => (g' q.1, g' q.2)) hpe
        have nmem : (g' U_Cube.E[i].1, g' U_Cube.E[i].2) ∉ A := of_decide_eq_false (hdi.trans hb)
        rcases full _ (List.getElem_mem hi) with m | m
        · exact absurd m nmem
        · rw [q]; exact m
      · rw [hb, Bool.cond_true] at hpe
        have q : (g' (tau k p.1), g' (tau k p.2)) = (g' U_Cube.E[i].1, g' U_Cube.E[i].2) :=
          congrArg (fun q : ℕ × ℕ => (g' q.1, g' q.2)) hpe
        rw [q]
        exact of_decide_eq_true (hdi.trans hb)
  have hinj : ∀ l : List (Fin 8 × Fin 8), Set.InjOn (fun x => g' (tau k x)) ↑(supp l.toFinset) :=
    fun _ x _ y _ e => tinj x y (inj _ _ (tlt x) (tlt y) e)
  rw [key]
  unfold lst
  split
  · exact Obstruction.sporadic sp4 sp4_mem _ (hinj _)
  · exact Obstruction.sporadicRev sp4 sp4_mem _ (hinj _)

end Seven.Tables.CubeCopies
