module

public import Draft.Core.SpanningRequests
public import Draft.Core.FourPoleRequests

@[expose] public section

/-!
# The closed cases for two arcs and for a replacement tree

After a matching of new arcs restores the four missing exterior degrees,
the completed graph is cubic. A spanning obstruction is either the whole
graph or lacks exactly one edge joining its two vertices of degree two.
-/

namespace Seven

variable {G J S D : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f : ℕ × ℕ} {n z w : ℕ}

theorem C4C.matching_completion (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    (ports : supp D = outerPorts G X) (sep : SeparatePorts D)
    (ne : ∀ p ∈ D, p.1 ≠ p.2) (fresh : Disjoint (del G X) D) :
    supp (del G X ∪ D) = supp G \ X ∧ ∀ v ∈ supp (del G X ∪ D), deg (del G X ∪ D) v = 3 := by
  have degree (v : ℕ) (hv : v ∈ supp G \ X) : deg (del G X ∪ D) v = 3 := by
    obtain ⟨old,away⟩ := Finset.mem_sdiff.1 hv
    have orig := deg_del h.oriented away
    have cubic := h.cubic v old
    rw [deg_union fresh]
    by_cases active : v ∈ supp D
    · have ext := mem_outerPorts.1 (ports ▸ active)
      obtain ⟨x,hx,adj⟩ := ext.2
      have pos := Finset.card_pos.2 (show (nbs G v ∩ X).Nonempty from
        ⟨x,Finset.mem_inter.2 ⟨mem_nbs.2 adj,hx⟩⟩)
      have bound := h.fourPole_degree sub large room four hv
      have present := deg_pos.2 active
      have one := sep.degree ne v
      omega
    · have none : nbs G v ∩ X = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro x hx
        obtain ⟨nb,hx⟩ := Finset.mem_inter.1 hx
        exact active (ports ▸ mem_outerPorts.2 ⟨away,x,hx,mem_nbs.1 nb⟩)
      rw [none,Finset.card_empty] at orig
      rw [deg_eq_zero.2 active]
      omega
  have support : supp (del G X ∪ D) = supp G \ X := by
    rw [supp_union]
    refine Finset.Subset.antisymm (Finset.union_subset supp_del (ports ▸ Finset.filter_subset _ _)) ?_
    intro v hv
    rw [← supp_union, ← deg_pos, degree v hv]
    decide +kernel
  exact ⟨support,fun v hv => degree v (support ▸ hv)⟩

/-- A cubic obstruction, or a spanning obstruction with one extra arc
between its two vertices of degree two. -/
def ClosedCompletion (J : Finset (ℕ × ℕ)) : Prop :=
  Obstruction J ∨ ∃ (S : Finset (ℕ × ℕ)) (e : ℕ × ℕ), Obstruction S ∧ e ∉ S ∧
    J = insert e S ∧ supp S = supp J ∧ deg S e.1 = 2 ∧ deg S e.2 = 2 ∧
    ∀ v ∈ supp S, v ≠ e.1 → v ≠ e.2 → deg S v = 3

theorem closed_of_spanning (bound : ObstructionAttachment) (bad : Obstruction S)
    (inc : S ⊆ J) (spans : supp S = supp J) (ori : Oriented J)
    (cubic : ∀ v ∈ supp J, deg J v = 3) : ClosedCompletion J := by
  have sub := subcubic_of_supp fun v hv => (cubic v hv).le
  rcases Completion.spanning_completion bound bad inc spans ori sub with eq | ⟨⟨u,v⟩,missing,eq⟩
  · exact Or.inl (eq ▸ bad)
  · have arc : (u,v) ∈ J := eq ▸ Finset.mem_insert_self _ _
    have uv := ori.ne_of_nb (Or.inl arc)
    have hitU := cubic _ (left_mem_supp arc)
    have hitV := cubic _ (right_mem_supp arc)
    rw [eq,deg_insert missing] at hitU hitV
    simp [uv,uv.symm] at hitU hitV
    refine Or.inr ⟨S,(u,v),bad,missing,eq,spans,by change deg S u = 2; omega,by change deg S v = 2; omega,?_⟩
    intro p hp pu pv
    have degrees := cubic p (spans ▸ hp)
    rw [eq,deg_insert missing] at degrees
    simpa [pu.symm,pv.symm] using degrees

theorem EdgeClosure.maps_or_completion (m : EdgeClosure G J (supp G \ X) z w)
    (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (bound : ObstructionAttachment) (sub : X ⊆ supp G) (large : 3 ≤ X.card)
    (room : 3 ≤ (supp G \ X).card) (four : (cut G X).card = 4) : Maps J ∨ ClosedCompletion J := by
  rcases m.maps_or_spanning h s sound sub large room four with good | ⟨A,inc,bad,spans⟩
  · exact Or.inl good
  · exact Or.inr (closed_of_spanning bound bad inc spans m.oriented m.cubic)

theorem CoreFailure.two_new_arcs {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) (room : X.card + 3 ≤ (supp G).card)
    (four : (cut G X).card = 4) (ports : supp {e,f} = outerPorts G X)
    (sep : SeparatePorts {e,f}) (ne : ∀ p ∈ ({e,f} : Finset _), p.1 ≠ p.2)
    (outer : ∀ p ∈ ({e,f} : Finset _), ∀ v ∈ portPair p, OuterAt G X v)
    (opp : ∀ p ∈ ({e,f} : Finset _), (p.2,p.1) ∉ G)
    (fresh : Disjoint (del G X) {e,f}) :
    Maps (del G X ∪ {e,f}) ∨ PairTable.BetaRim G X e ∨ PairTable.BetaRim G X f ∨
      ClosedCompletion (del G X ∪ {e,f}) := by
  rcases h.fourPole_two_arcs s sound bound sub large (by rw [ports]) sep ne outer opp with
    good | beta | beta | ⟨A,inc,bad,spans,_⟩
  · exact Or.inl good
  · exact Or.inr (Or.inl beta)
  · exact Or.inr (Or.inr (Or.inl beta))
  · obtain ⟨support,cubic⟩ := h.graph.matching_completion sub large room four ports sep ne fresh
    obtain ⟨ori,_,_⟩ := legal_direct_requests h.graph.oriented h.subcubic sep ne outer opp
    exact Or.inr (Or.inr (Or.inr (closed_of_spanning bound bad inc (spans.trans support.symm) ori cubic)))

end Seven
