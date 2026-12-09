module

public import Draft.Core.BetaChart
public import Draft.Core.SquareChart

@[expose] public section

/-!
# Boundary slots of the punctured beta patch

Only the two subdivision vertices and the two ends of the missing arc
have a neighbour outside the six vertices. Each has exactly one. The
neighbour of an end of the missing arc is its given square corner.
-/

namespace Seven.BetaChart

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {a b : ℕ}

private theorem counts : ∀ (s t : Bool) (i : Fin 6), i ∈ supp (core s t).toFinset ∧
    deg (core s t).toFinset i = (if i=2 ∨ i=3 then 3 else 2) := by decide +kernel

theorem View.site (m : View G X a b) (i : Fin 6) : m.names i ∈ range m.names :=
  mem_range.2 ⟨i,rfl⟩

theorem View.away (m : View G X a b) (i : Fin 6) : m.names i ∉ X :=
  (Finset.mem_sdiff.1 (m.outside (m.site i))).2

theorem View.slots (m : View G X a b) (h : C4C G) (i : Fin 6) :
    (nbs G (m.names i) \ range m.names).card = (if i=2 ∨ i=3 then 0 else 1) := by
  have ⟨mem,num⟩ := counts m.p m.q i
  have inner : deg (inside G (range m.names)) (m.names i) = (if i=2 ∨ i=3 then 3 else 2) := by
    rw [m.inner,arcsOf_eq_ren,deg_ren m.names.injective.injOn mem,num]
  have edges := h.cubic _ (Finset.mem_sdiff.1 (m.outside (m.site i))).1
  rw [deg_eq_card_nbs h.oriented] at edges
  rw [deg_eq_card_nbs (h.oriented.mono inside_subset),nbs_inside,ite_eq_left (m.site i)] at inner
  have balance := Finset.card_sdiff_add_card_inter (nbs G (m.names i)) (range m.names)
  split_ifs at inner ⊢ <;> omega

theorem View.outer_unique (m : View G X a b) (h : C4C G) {i : Fin 6} {v w : ℕ}
    (vout : v ∉ range m.names) (wout : w ∉ range m.names)
    (vnb : Nb G (m.names i) v) (wnb : Nb G (m.names i) w) : v=w := by
  have cap : (nbs G (m.names i) \ range m.names).card ≤ 1 := by
    rw [m.slots h]
    split <;> decide +kernel
  exact Finset.card_le_one_iff.1 cap (Finset.mem_sdiff.2 ⟨mem_nbs.2 vnb,vout⟩)
    (Finset.mem_sdiff.2 ⟨mem_nbs.2 wnb,wout⟩)

theorem View.one_outer (m : View G X a b) (h : C4C G) (i : Fin 6) (isEnd : ¬ (i=2 ∨ i=3)) :
    ∃ v, v ∉ range m.names ∧ Nb G (m.names i) v := by
  have cap := m.slots h i
  rw [ite_eq_right isEnd] at cap
  obtain ⟨v,mem⟩ := Finset.card_pos.1 (by omega : 0 < (nbs G (m.names i) \ range m.names).card)
  obtain ⟨adj,away⟩ := Finset.mem_sdiff.1 mem
  exact ⟨v,away,mem_nbs.1 adj⟩

theorem View.no_outer (m : View G X a b) (h : C4C G) {i : Fin 6} (inside : i=2 ∨ i=3)
    {v : ℕ} (adj : Nb G (m.names i) v) : v ∈ range m.names := by
  by_contra away
  have pos := Finset.card_pos.2
    (show (nbs G (m.names i) \ range m.names).Nonempty from ⟨v,Finset.mem_sdiff.2 ⟨mem_nbs.2 adj,away⟩⟩)
  rw [m.slots h i,ite_eq_left inside] at pos
  omega

/-- Outside neighbours on the old square lie at the named square corner
whose spoke points to the given beta site. -/
theorem View.square_contact {c s : Fin 4 ↪ ℕ} {o : Fin 256} {i j : Fin 4}
    (m : View G (squareVertices c) (s i) (s j)) (sq : SquareChart G c s o) (u : Fin 6) {z : ℕ}
    (hit : z ∈ squareVertices c) (adj : Nb G (m.names u) z) :
    ∃ k, z = c k ∧ s k = m.names u := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.1 hit
  refine ⟨k,rfl,?_⟩
  rcases (sq.stars k _).1 adj.symm with eq | eq | eq
  · exact (m.away u (eq ▸ Finset.mem_map.2 ⟨_,Finset.mem_univ _,rfl⟩)).elim
  · exact (m.away u (eq ▸ Finset.mem_map.2 ⟨_,Finset.mem_univ _,rfl⟩)).elim
  · exact eq.symm

end Seven.BetaChart
