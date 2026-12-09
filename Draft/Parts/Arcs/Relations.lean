module

public import Draft.Parts.Arcs.Sparse

@[expose] public section

/-!
# Relations on `Fin n` and arc sets

`arcsRel D` is the arc set of a relation, `arcsNat D` the same with the names `Fin.val`.  Valency is degree,
the crossing edges of the library are the cut, maps are maps, `IsEdgeConnected 3` gives `ThreeConnected`,
connectedness gives nonempty cuts, `CliqueFree 3` and `¬ HasK23` give the corresponding statements on `Nb`.
-/
namespace Seven

section Rel
variable {n : ℕ} {D : Fin n → Fin n → Prop} {u v w : Fin n}

open Classical in
/-- the arcs of a relation -/
noncomputable def arcsRel (D : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => D e.1 e.2

theorem relationArcs_eq : relationArcs D = (arcsRel D).toList := rfl

@[simp] theorem mem_arcsRel {e : Fin n × Fin n} : e ∈ arcsRel D ↔ D e.1 e.2 := by
  classical
  simp [arcsRel]
theorem mem_arcsRel' : (u, v) ∈ arcsRel D ↔ D u v := mem_arcsRel
@[simp] theorem nb_arcsRel : Nb (arcsRel D) u v ↔ D u v ∨ D v u := by simp [Nb]

@[simp] theorem oriented_arcsRel : Oriented (arcsRel D) ↔ IsAsymmetric D := by
  simp [Oriented, IsAsymmetric]

theorem deg_arcsRel (asym : IsAsymmetric D) (v : Fin n) : deg (arcsRel D) v = valency D v := by
  rw [← (relation_arcs D asym).2 v, relationArcs_eq, arcDegree_toList]

theorem subcubic_arcsRel (asym : IsAsymmetric D) : Subcubic (arcsRel D) ↔ ∀ v, valency D v ≤ 3 := by
  simp only [Subcubic, deg_arcsRel asym]

theorem card_cut_arcsRel (s : Finset (Fin n)) :
    (cut (arcsRel D) s).card = (crossingEdges (relationArcs D) s).length := by
  rw [relationArcs_eq, crossingEdges, ← List.countP_eq_length_filter, countP_toList]
  congr 1
  ext e
  simp only [mem_cut, Finset.mem_filter, decide_eq_true_eq]
  tauto

theorem qmap_arcsRel {f : Fin n → Fin 7} : QMap (arcsRel D) f ↔ ∀ u v, D u v → paley (f u) (f v) :=
  ⟨fun h u v k => h (u, v) (mem_arcsRel'.2 k), fun h _ he => h _ _ (mem_arcsRel.1 he)⟩
theorem maps_arcsRel : Maps (arcsRel D) ↔ ∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v) := by
  simp only [Maps, qmap_arcsRel]

theorem mem_supp_arcsRel (h : 0 < valency D v) : v ∈ supp (arcsRel D) := by
  classical
  unfold valency at h
  obtain ⟨w, hw⟩ := Finset.card_pos.1 h
  rw [Finset.mem_filter] at hw
  exact (nb_arcsRel.2 hw.2).left_mem
theorem supp_arcsRel (h : ∀ v, 0 < valency D v) : supp (arcsRel D) = Finset.univ :=
  Finset.eq_univ_of_forall fun v => mem_supp_arcsRel (h v)

/-- a cubic relation with `ThreeConnected` has the cut property of `C4C.three` -/
theorem three_arcsRel (cubic : ∀ v, valency D v = 3) (h : ThreeConnected D) :
    ∀ Y ⊂ supp (arcsRel D), Y.Nonempty → 3 ≤ (cut (arcsRel D) Y).card := by
  rw [supp_arcsRel fun v => by rw [cubic]; omega]
  intro Y hY hn
  rw [card_cut_arcsRel]; exact h Y hY hn

theorem cubic_arcsRel (asym : IsAsymmetric D) (cubic : ∀ v, valency D v = 3) :
    ∀ v ∈ supp (arcsRel D), deg (arcsRel D) v = 3 := fun v _ => by rw [deg_arcsRel asym, cubic]

theorem adj_underlying : (underlying D).Adj u v ↔ u ≠ v ∧ (D u v ∨ D v u) := SimpleGraph.fromRel_adj _ _ _
theorem adj_underlying_iff (asym : IsAsymmetric D) : (underlying D).Adj u v ↔ Nb (arcsRel D) u v := by
  rw [adj_underlying, nb_arcsRel]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim (fun k => asym _ _ k k) fun k => asym _ _ k k

/-- three-edge-connected in the sense of the library -/
theorem threeConnected_of_edgeConnected (h : (underlying D).IsEdgeConnected 3) : ThreeConnected D := by
  classical
  intro S hS hn
  rw [← card_cut_arcsRel]
  by_contra lt
  rw [not_le] at lt
  obtain ⟨u, hu⟩ := hn
  obtain ⟨w, -, hw⟩ := Finset.exists_of_ssubset hS
  let E : Finset (Sym2 (Fin n)) := (cut (arcsRel D) S).image fun e => s(e.1, e.2)
  have hE : (E : Set (Sym2 (Fin n))).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have := Finset.card_image_le (s := cut (arcsRel D) S) (f := fun e => s(e.1, e.2))
    have : E.card < 3 := lt_of_le_of_lt this lt
    exact_mod_cast this
  obtain ⟨p⟩ := h u w hE
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (S : Set (Fin n)) hu hw
  have adj := d.adj
  rw [SimpleGraph.deleteEdges_adj, adj_underlying] at adj
  apply adj.2
  simp only [Finset.mem_coe] at h1 h2
  rcases adj.1.2 with k | k
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(d.fst, d.snd), mem_cut.2 ⟨mem_arcsRel'.2 k, by simp [h1, h2]⟩, rfl⟩)
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(d.snd, d.fst), mem_cut.2 ⟨mem_arcsRel'.2 k, by simp [h1, h2]⟩,
      Sym2.eq_swap⟩)

/-- in a connected relation every nontrivial cut has an arc -/
theorem cut_nonempty_of_connected (h : (underlying D).Connected) (S : Finset (Fin n)) (hS : S ⊂ Finset.univ)
    (hn : S.Nonempty) : (cut (arcsRel D) S).Nonempty := by
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨w, -, hw⟩ := Finset.exists_of_ssubset hS
  obtain ⟨p⟩ := h.preconnected u w
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (S : Set (Fin n)) hu (by simpa using hw)
  have adj := d.adj
  rw [adj_underlying] at adj
  simp only [Finset.mem_coe] at h1 h2
  rcases adj.2 with k | k
  · exact ⟨(d.fst, d.snd), mem_cut.2 ⟨mem_arcsRel'.2 k, by simp [h1, h2]⟩⟩
  · exact ⟨(d.snd, d.fst), mem_cut.2 ⟨mem_arcsRel'.2 k, by simp [h1, h2]⟩⟩

/-- no triangle -/
theorem no_triangle_arcsRel (asym : IsAsymmetric D) (h : (underlying D).CliqueFree 3) (a b c : Fin n)
    (ab : Nb (arcsRel D) a b) (bc : Nb (arcsRel D) b c) (ac : Nb (arcsRel D) a c) : False := by
  rw [← adj_underlying_iff asym] at ab bc ac
  exact h {a, b, c} ((SimpleGraph.is3Clique_triple_iff).2 ⟨ab, ac, bc⟩)

/-- no K2,3 -/
theorem no_k23_arcsRel (asym : IsAsymmetric D) (h : ¬ HasK23 (underlying D)) (x y a b c : Fin n) (xy : x ≠ y)
    (abc : [a, b, c].Nodup) (xa : Nb (arcsRel D) x a) (xb : Nb (arcsRel D) x b) (xc : Nb (arcsRel D) x c)
    (ya : Nb (arcsRel D) y a) (yb : Nb (arcsRel D) y b) (yc : Nb (arcsRel D) y c) : False := by
  simp only [← adj_underlying_iff asym] at xa xb xc ya yb yc
  exact h ⟨x, y, a, b, c, xy, abc, xa, xb, xc, ya, yb, yc⟩

/-! ### names in ℕ -/

/-- the arcs of a relation with the names `Fin.val` -/
noncomputable def arcsNat (D : Fin n → Fin n → Prop) : Finset (ℕ × ℕ) := ren Fin.val (arcsRel D)

theorem val_injOn : Set.InjOn (Fin.val : Fin n → ℕ) (supp (arcsRel D) : Set (Fin n)) :=
  Fin.val_injective.injOn
theorem mem_arcsNat {a b : ℕ} : (a, b) ∈ arcsNat D ↔ ∃ (ha : a < n) (hb : b < n), D ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [arcsNat, mem_ren, mem_arcsRel, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨u, v, h, rfl, rfl⟩; exact ⟨u.2, v.2, h⟩
  · rintro ⟨ha, hb, h⟩; exact ⟨_, _, h, rfl, rfl⟩
theorem val_mem_arcsNat : (u.val, v.val) ∈ arcsNat D ↔ D u v := by
  rw [mem_arcsNat]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.2, v.2, h⟩⟩
theorem oriented_arcsNat (asym : IsAsymmetric D) : Oriented (arcsNat D) :=
  (oriented_arcsRel.2 asym).ren val_injOn
theorem subcubic_arcsNat (asym : IsAsymmetric D) (h : ∀ v, valency D v ≤ 3) : Subcubic (arcsNat D) :=
  ((subcubic_arcsRel asym).2 h).ren val_injOn
theorem card_supp_arcsNat : (supp (arcsNat D)).card = (supp (arcsRel D)).card := card_supp_ren val_injOn
theorem card_supp_arcsNat_le : (supp (arcsNat D)).card ≤ n := by
  rw [card_supp_arcsNat]; exact (Finset.card_le_univ _).trans (by simp)
theorem maps_arcsNat : Maps (arcsNat D) ↔ ∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v) := by
  rw [arcsNat, maps_ren_iff val_injOn, maps_arcsRel]

end Rel
end Seven
