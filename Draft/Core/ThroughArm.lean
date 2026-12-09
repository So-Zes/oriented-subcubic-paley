module

public import Draft.Core.ThroughRing

@[expose] public section

/-!
# Removing the smooth outer neighbour of a through pentagon

The two ends of the directed path through the smooth neighbour are
outside the entire pentagon. Together with the four other outer
neighbours they are six distinct surviving vertices.
-/

namespace Seven.Through
variable {G : Finset (ℕ × ℕ)} {v s : Fin 5 → ℕ} {p r : ℕ}

structure Arm (G : Finset (ℕ × ℕ)) (v s : Fin 5 → ℕ) (p r : ℕ) : Prop where
  rim : Rim G v s
  star : Star G (s 0) (v 0) p r
  incoming : (p,s 0) ∈ G
  outgoing : (s 0,r) ∈ G

theorem Rim.smooth_arm (h : Rim G v s) (graph : C4C G) (unblocked : ¬ Blocks G (s 0) (v 0)) :
    ∃ p r, Arm G v s p r := by
  obtain ⟨a,b,st⟩ := exists_star₁ graph.oriented (graph.cubic _ (h.port 0).right_mem) (h.port 0).symm
  obtain ⟨d,ha,hb⟩ := (st.not_blocks_iff graph.oriented).1 unblocked
  cases d
  · exact ⟨a,b,h,st,ha,hb⟩
  · exact ⟨b,a,h,st.swap,hb,ha⟩

def inside (v s : Fin 5 → ℕ) : Fin 6 → ℕ := Fin.snoc v (s 0)
def ports (s : Fin 5 → ℕ) (p r : ℕ) : Fin 6 → ℕ := [p,r,s 1,s 2,s 3,s 4].get

def tailPort (i : Fin 4) : Fin 6 := Fin.natAdd 2 i

theorem tail_name (s : Fin 5 → ℕ) (p r : ℕ) (i : Fin 4) :
    ports s p r (tailPort i) = s i.succ := by fin_cases i <;> rfl

def Usable (e : Fin 6 × Fin 6) : Prop :=
  e = (1,0) ∨ ∃ i j : Fin 4, e = (tailPort i,tailPort j)

instance (e : Fin 6 × Fin 6) : Decidable (Usable e) := by unfold Usable; infer_instance

def ForkLabels (b : Fin 6 → Fin 7) : Prop := paley (b 1) (b 0) ∧
  ∃ x y, paley x (b 2) ∧ paley x (b 3) ∧ paley x y ∧ paley (b 4) y ∧ paley (b 5) y

def core : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)]
def site : Fin 6 → Fin 6 := ![5,5,1,2,3,4]
def contacts := (List.finRange 6).map fun i => (site i,i)

namespace Arm
variable (arm : Arm G v s p r)
include arm

theorem apart (girth : Girth5 G) (sep : NoSharedPentagon G) :
    (∀ i, p ≠ v i ∧ r ≠ v i) ∧ (∀ i, p ≠ s i ∧ r ≠ s i) := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩⟩
  · intro eq
    have same := arm.rim.spoke_only girth (eq ▸ arm.star.nb₂.symm)
    exact arm.star.ab (same ▸ eq.symm)
  · intro eq
    have same := arm.rim.spoke_only girth (eq ▸ arm.star.nb₃.symm)
    exact arm.star.ac (same ▸ eq.symm)
  · intro eq
    exact arm.rim.independent girth sep 0 i (eq ▸ arm.star.nb₂)
  · intro eq
    exact arm.rim.independent girth sep 0 i (eq ▸ arm.star.nb₃)

theorem inner_injective : Function.Injective (inside v s) :=
  Fin.snoc_injective_iff.2 ⟨arm.rim.copy.1,fun ⟨i,eq⟩ => arm.rim.chart.patch.outer i 0 eq.symm⟩

theorem outer_injective (girth : Girth5 G) (sep : NoSharedPentagon G) : Function.Injective (ports s p r) := by
  apply List.nodup_iff_injective_get.1
  have diff := arm.rim.different girth
  have apart := (arm.apart girth sep).2
  have tail : [s 1,s 2,s 3,s 4].Nodup := (by decide +kernel : ([1,2,3,4] : List (Fin 5)).Nodup).map diff
  exact List.nodup_cons.2 ⟨by simp [arm.star.bc,fun i => (apart i).1],
    List.nodup_cons.2 ⟨by simp [fun i => (apart i).2],tail⟩⟩

theorem outside (girth : Girth5 G) (sep : NoSharedPentagon G) (i j : Fin 6) : ports s p r j ≠ inside v s i := by
  obtain ⟨toV,toS⟩ := arm.apart girth sep
  refine Fin.lastCases ?_ (fun i => ?_) i
  · fin_cases j
    · exact (toS 0).1
    · exact (toS 0).2
    all_goals exact (arm.rim.different girth).ne (by decide)
  · rw [inside,Fin.snoc_castSucc]
    fin_cases j
    · exact (toV i).1
    · exact (toV i).2
    all_goals apply arm.rim.chart.patch.outer

theorem contact (j : Fin 6) : Nb G (inside v s (site j)) (ports s p r j) := by
  fin_cases j
  · exact arm.star.nb₂
  · exact arm.star.nb₃
  · exact arm.rim.port 1
  · exact arm.rim.port 2
  · exact arm.rim.port 3
  · exact arm.rim.port 4

theorem outer_at (girth : Girth5 G) (sep : NoSharedPentagon G) (j : Fin 6) :
    OuterAt G (range (inside v s)) (ports s p r j) := by
  refine ⟨?_,_,mem_range.2 ⟨site j,rfl⟩,(arm.contact j).symm⟩
  rintro hv
  obtain ⟨i,eq⟩ := mem_range.1 hv
  exact arm.outside girth sep i j eq.symm

theorem subset : range (inside v s) ⊆ supp G := by
  intro x hx
  obtain ⟨i,rfl⟩ := mem_range.1 hx
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact arm.star.mem_supp
  · simpa only [inside,Fin.snoc_castSucc] using (arm.rim.step j).left_mem

theorem size : (range (inside v s)).card = 6 := by
  rw [range,Finset.card_image_of_injective _ arm.inner_injective,Finset.card_univ,Fintype.card_fin]

private def sides : Fin 6 → (Fin 6 ⊕ Fin 6) × (Fin 6 ⊕ Fin 6) × (Fin 6 ⊕ Fin 6) :=
  ![(.inl 4,.inl 1,.inl 5),(.inl 0,.inl 2,.inr 2),(.inl 1,.inl 3,.inr 3),
    (.inl 2,.inl 4,.inr 4),(.inl 3,.inl 0,.inr 5),(.inl 0,.inr 0,.inr 1)]

set_option synthInstance.maxSize 256 in
theorem patch (graph : C4C G) (girth : Girth5 G) (sep : NoSharedPentagon G) :
    Patch G (inside v s) (ports s p r) core contacts := by
  have rimStar (i : Fin 5) : Star G (v i) (v (i+4)) (v (i+1)) (s i) :=
    star_of_three graph.oriented (graph.cubic _ (arm.rim.step i).left_mem).le
      (arm.rim.copy.1.ne ((by decide +kernel : ∀ i : Fin 5, i+4 ≠ i+1) i))
      (arm.rim.chart.patch.outer _ _).symm (arm.rim.chart.patch.outer _ _).symm
      (arm.rim.previous i) (arm.rim.step i) (arm.rim.port i)
  apply patch_of_stars arm.inner_injective (arm.outside girth sep) sides _ (by decide +kernel) (by decide +kernel)
  intro i
  fin_cases i
  · exact rimStar 0
  · exact rimStar 1
  · exact rimStar 2
  · exact rimStar 3
  · exact rimStar 4
  · exact arm.star

end Arm
end Seven.Through
