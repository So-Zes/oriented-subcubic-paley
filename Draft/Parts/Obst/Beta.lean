module

public import Draft.Parts.Obst.Deg
public import Draft.Parts.Arcs.Short
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# A vertex of degree two in a member of the list

`obs_pivot`: if a vertex v of a member S of the list has degree at most two in S, then S is a chain, v is the
middle vertex of one of its β ends, and the rest forces equal labels on the two neighbours of v:
`Forces true (del S {v}) u u'` with u → v → u' in S.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

theorem sporadic_threeB : ∀ l ∈ sporadic, threeB l = true ∧ threeB (l.map Prod.swap) = true := by
  decide +kernel

theorem supp_toFinset_swap' (l : List (Fin 8 × Fin 8)) :
    supp (l.map Prod.swap).toFinset = supp l.toFinset := by
  ext v; simp [supp]; tauto

theorem supp_ren' {W : Type*} [DecidableEq W] (g : V → W) (A : Finset (V × V)) :
    supp (ren g A) = (supp A).image g := by
  ext w; simp [supp, ren]; aesop

theorem three_deg {A : Finset (V × V)} {v : V} (o : Oriented A) (h : Three A v) : 3 ≤ deg A v := by
  obtain ⟨p, q, r, pq, pr, qr, hp, hq, hr⟩ := h
  rw [deg_eq_card_nbs o]
  have : ({p, q, r} : Finset V) ⊆ nbs A v := by
    intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> simpa
  have c : ({p, q, r} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [pq, pr]), Finset.card_pair qr]
  exact c ▸ Finset.card_le_card this

theorem sporadic_three_all' {l : List (Fin 8 × Fin 8)} (hl : l ∈ sporadic) {g : Fin 8 → V}
    (hg : Set.InjOn g ↑(supp l.toFinset)) : ∀ v ∈ supp (arcsOf g l), Three (arcsOf g l) v := by
  intro v hv
  rw [arcsOf_eq_ren, supp_ren'] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  rw [arcsOf_eq_ren]
  exact (three_of_threeB (sporadic_threeB l hl).1 hu).ren hg

theorem sporadic_rev_three_all' {l : List (Fin 8 × Fin 8)} (hl : l ∈ sporadic) {g : Fin 8 → V}
    (hg : Set.InjOn g ↑(supp l.toFinset)) :
    ∀ v ∈ supp (arcsOf g (l.map Prod.swap)), Three (arcsOf g (l.map Prod.swap)) v := by
  intro v hv
  rw [arcsOf_eq_ren, supp_ren'] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  rw [arcsOf_eq_ren]
  exact (three_of_threeB (sporadic_threeB l hl).2 hu).ren (by rwa [supp_toFinset_swap'])

/-- a vertex of degree at most two in a member of the list is a β vertex; cut it off -/
theorem obs_pivot {S : Finset (V × V)} {v : V} (h : Obstruction S) (o : Oriented S) (hv : v ∈ supp S)
    (h2 : deg S v ≤ 2) : ∃ u u', (u, v) ∈ S ∧ (v, u') ∈ S ∧ Forces true (del S {v}) u u' := by
  cases h with
  | @chain A B x y hA hB d =>
    rcases chain_beta hA hB d hv h2 with a | b
    · obtain ⟨u, u', h1, h2, f⟩ := pivot a B hB d
      exact ⟨u, u', Finset.mem_union_left _ h1, Finset.mem_union_left _ h2, f⟩
    · obtain ⟨u, u', h1, h2, f⟩ := pivot b A hA (by rw [Finset.inter_comm, d])
      refine ⟨u, u', by simp [h1], by simp [h2], ?_⟩
      rwa [Finset.union_comm] at f
  | sporadic l hl g hg =>
    have := three_deg o (sporadic_three_all' hl hg v hv); omega
  | sporadicRev l hl g hg =>
    have := three_deg o (sporadic_rev_three_all' hl hg v hv); omega

end Seven.Obst
