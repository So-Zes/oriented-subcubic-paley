module

public import Draft.Core.Pentagon

@[expose] public section

/-!
# Simultaneous smoothings

A marked graph embeds into the ambient graph after subdividing every
marked edge with its own fresh vertex. Each surviving incidence at a vertex
injects into a distinct ambient incidence, including when many marks share
one endpoint.
-/

namespace Seven
namespace MarkTable

/-- Restrict a subdivision in the full exterior to the arcs of a single
obstruction. Marks outside that obstruction make no contribution. -/
structure MarkedCopy (S G M : Finset (ℕ × ℕ)) (z : (ℕ × ℕ) → ℕ) : Prop where
  subset : M ⊆ S
  old : S \ M ⊆ G
  separate : Set.InjOn z ↑M
  fresh : ∀ p ∈ M, z p ∉ supp S
  legs : ∀ p ∈ M, Nb G p.1 (z p) ∧ Nb G (z p) p.2

theorem MarkedCopy.restrict {S A G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (h : MarkedCopy A G M z) (sub : S ⊆ A) : MarkedCopy S G (S ∩ M) z := by
  refine ⟨Finset.inter_subset_left, ?_, h.separate.mono (by exact_mod_cast Finset.inter_subset_right),
    fun p hp hv => h.fresh p (Finset.mem_inter.1 hp).2 (supp_mono sub hv),
    fun p hp => h.legs p (Finset.mem_inter.1 hp).2⟩
  intro p hp
  obtain ⟨inS, unmarked⟩ := Finset.mem_sdiff.1 hp
  exact h.old (Finset.mem_sdiff.2 ⟨sub inS, fun hm => unmarked (Finset.mem_inter.2 ⟨inS,hm⟩)⟩)

private def edgeAt (S : Finset (ℕ × ℕ)) (v w : ℕ) : ℕ × ℕ :=
  if (v,w) ∈ S then (v,w) else (w,v)

private theorem edgeAt_mem {S : Finset (ℕ × ℕ)} {v w : ℕ} (h : Nb S v w) :
    edgeAt S v w ∈ S := by
  unfold edgeAt
  split <;> rename_i d
  · exact d
  · exact h.resolve_left d

private theorem at_inj (S : Finset (ℕ × ℕ)) (v : ℕ) : Function.Injective (edgeAt S v) := by
  intro w t eq
  unfold edgeAt at eq
  split at eq <;> split at eq <;> simp_all

theorem MarkedCopy.oriented {A G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (h : MarkedCopy A G M z) (o : Oriented G) (g : Girth5 G)
    (ne : ∀ p ∈ M, p.1 ≠ p.2) : Oriented A := by
  intro u v uv vu
  by_cases m : (u,v) ∈ M
  · obtain ⟨ua,av⟩ := h.legs _ m
    by_cases n : (v,u) ∈ M
    · obtain ⟨vb,bu⟩ := h.legs _ n
      have same := g.unique (ne _ m) ua av.symm bu.symm vb
      exact ne _ m (Prod.mk.inj (h.separate m n same)).1
    · exact g.three _ _ _ ua av (Or.inr (h.old (Finset.mem_sdiff.2 ⟨vu,n⟩)))
  · have old := h.old (Finset.mem_sdiff.2 ⟨uv,m⟩)
    by_cases n : (v,u) ∈ M
    · obtain ⟨vb,bu⟩ := h.legs _ n
      exact g.three _ _ _ vb bu (Or.inr old)
    · exact o u v old (h.old (Finset.mem_sdiff.2 ⟨vu,n⟩))

theorem MarkedCopy.deg_le {A G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (h : MarkedCopy A G M z) (o : Oriented A) (og : Oriented G) (v : ℕ) : deg A v ≤ deg G v := by
  let map (w : ℕ) := if edgeAt A v w ∈ M then z (edgeAt A v w) else w
  rw [deg_eq_card_nbs o, deg_eq_card_nbs og]
  apply Finset.card_le_card_of_injOn map
  · intro w hw
    apply mem_nbs.2
    have nb := mem_nbs.1 hw
    have isArc := edgeAt_mem nb
    by_cases m : edgeAt A v w ∈ M
    · rw [show map w = z (edgeAt A v w) by simp [map,m]]
      have legs := h.legs _ m
      by_cases dir : (v,w) ∈ A
      · simpa [edgeAt,dir] using legs.1
      · simpa [edgeAt,dir] using legs.2.symm
    · rw [show map w = w by simp [map,m]]
      have arc := h.old (Finset.mem_sdiff.2 ⟨isArc,m⟩)
      by_cases dir : (v,w) ∈ A
      · exact Or.inl (by simpa [edgeAt,dir] using arc)
      · exact Or.inr (by simpa [edgeAt,dir] using arc)
  · intro w hw t ht eq
    by_cases mw : edgeAt A v w ∈ M <;> by_cases mt : edgeAt A v t ∈ M <;>
      simp only [map,mw,mt,↓reduceIte] at eq
    · exact at_inj A v (h.separate mw mt eq)
    · exact False.elim (h.fresh _ mw (eq ▸ (mem_nbs.1 ht).right_mem))
    · exact False.elim (h.fresh _ mt (eq ▸ (mem_nbs.1 hw).right_mem))
    · exact eq

end MarkTable
end Seven
