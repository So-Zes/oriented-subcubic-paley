module

public import Draft.Core.RequestAssembly

@[expose] public section

/-!
# Adding disjoint directed requests

Every affected port uses at most one incidence. The degree argument works
for any number of directed requests, independently of which obstacles to a
Paley map they may produce.
-/

namespace Seven

/-- Distinct requests use disjoint unordered pairs of ports. -/
def SeparatePorts (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, p ≠ q → Disjoint (portPair p) (portPair q)

theorem SeparatePorts.mono {D T : Finset (ℕ × ℕ)} (h : SeparatePorts T) (sub : D ⊆ T) :
    SeparatePorts D := fun p hp q hq => h p (sub hp) q (sub hq)

theorem mem_supp_ports {D : Finset (ℕ × ℕ)} {v : ℕ} :
    v ∈ supp D ↔ ∃ p ∈ D, v ∈ portPair p := by
  constructor
  · intro hv
    obtain ⟨w, hw | hw⟩ := mem_supp.1 hv
    · exact ⟨(v,w), hw, by simp [portPair]⟩
    · exact ⟨(w,v), hw, by simp [portPair]⟩
  · rintro ⟨⟨a,b⟩, hp, hv⟩
    simp only [portPair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact left_mem_supp hp
    · exact right_mem_supp hp

theorem SeparatePorts.same {D : Finset (ℕ × ℕ)} (h : SeparatePorts D)
    {p q : ℕ × ℕ} {v : ℕ} (hp : p ∈ D) (hq : q ∈ D)
    (vp : v ∈ portPair p) (vq : v ∈ portPair q) : p = q := by
  by_contra ne
  exact Finset.disjoint_left.1 (h p hp q hq ne) vp vq

theorem SeparatePorts.oriented {D : Finset (ℕ × ℕ)} (h : SeparatePorts D)
    (ne : ∀ p ∈ D, p.1 ≠ p.2) : Oriented D := by
  intro u v a b
  have eq := h.same (v := u) a b (by simp [portPair]) (by simp [portPair])
  exact ne _ a (Prod.mk.inj eq).1

/-- A matching of loopless arcs contributes at most one incidence per name. -/
theorem SeparatePorts.degree {D : Finset (ℕ × ℕ)} (h : SeparatePorts D)
    (ne : ∀ p ∈ D, p.1 ≠ p.2) (v : ℕ) : deg D v ≤ 1 := by
  rw [deg_eq_card_nbs (h.oriented ne)]
  apply Finset.card_le_one.2
  intro x hx y hy
  rcases mem_nbs.1 hx with hx | hx <;> rcases mem_nbs.1 hy with hy | hy
  · exact (Prod.mk.inj (h.same (v := v) hx hy (by simp [portPair]) (by simp [portPair]))).2
  · have eq := Prod.mk.inj (h.same (v := v) hx hy (by simp [portPair]) (by simp [portPair]))
    exact eq.2.trans eq.1
  · have eq := Prod.mk.inj (h.same (v := v) hx hy (by simp [portPair]) (by simp [portPair]))
    exact eq.1.trans eq.2
  · exact (Prod.mk.inj (h.same (v := v) hx hy (by simp [portPair]) (by simp [portPair]))).1

/-- The whole set of direct arc requests is legal even when some requested
arcs were already present in the original orientation. -/
theorem legal_direct_requests {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {D : Finset (ℕ × ℕ)}
    (o : Oriented G) (d : Subcubic G) (sep : SeparatePorts D)
    (ne : ∀ p ∈ D, p.1 ≠ p.2) (outer : ∀ p ∈ D, ∀ v ∈ portPair p, OuterAt G X v)
    (opp : ∀ p ∈ D, (p.2, p.1) ∉ G) :
    Oriented (del G X ∪ D) ∧ Subcubic (del G X ∪ D) ∧ supp (del G X ∪ D) ⊆ supp G \ X := by
  refine ⟨oriented_union.2 ⟨o.del X, sep.oriented ne, fun _ _ he hd => opp _ hd (del_subset he)⟩,
    fun v => ?_, ?_⟩
  · have le := deg_union_le (del G X) D v
    by_cases hv : v ∈ supp D
    · obtain ⟨p, hp, vp⟩ := mem_supp_ports.1 hv
      have a := (outer p hp v vp).capacity o d
      have b := sep.degree ne v
      omega
    · rw [deg_eq_zero.2 hv, Nat.add_zero] at le
      exact le.trans (d.del X v)
  · rw [supp_union]
    apply Finset.union_subset supp_del
    intro v hv
    obtain ⟨p, hp, vp⟩ := mem_supp_ports.1 hv
    exact (outer p hp v vp).mem_exterior

/-- An inequality sharing its whole ordered pair with a direct arc will be
removed. Each remaining inequality uses ports untouched by all direct arcs. -/
theorem port_unused_direct {D R : Finset (ℕ × ℕ)} (sep : SeparatePorts (D ∪ R))
    {p : ℕ × ℕ} (hp : p ∈ R \ D) {v : ℕ} (hv : v ∈ portPair p) : v ∉ supp D := by
  intro hd
  obtain ⟨q, hq, hqv⟩ := mem_supp_ports.1 hd
  obtain ⟨hpr, hpd⟩ := Finset.mem_sdiff.1 hp
  have eq := sep.same (Finset.mem_union_right D hpr) (Finset.mem_union_left R hq) hv hqv
  exact hpd (eq ▸ hq)

end Seven
