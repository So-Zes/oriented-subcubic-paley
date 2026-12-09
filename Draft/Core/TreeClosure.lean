module

public import Draft.Core.FourPoleExterior

@[expose] public section

/-!
# Replacing a four-pole by a cubic two-vertex tree

If a cut separates the two new centres, their edge crosses it. A cut with
old vertices on both sides has at least two more edges in the exterior.
If the centres stay together, the other shore has its original cut size.
-/

namespace Seven

variable {V : Type*} [DecidableEq V] {G J : Finset (V × V)} {B X : Finset V} {z w : V}

/-- A cubic replacement with one new edge between its two centres. Its
agreement on old arcs allows arbitrary orientations on the five tree arcs. -/
structure EdgeClosure (G J : Finset (V × V)) (B : Finset V) (z w : V) : Prop where
  oriented : Oriented J
  cubic : ∀ v ∈ supp J, deg J v = 3
  support : supp J = insert z (insert w B)
  old_arcs : inside J B = inside G B
  fresh_z : z ∉ B
  fresh_w : w ∉ B
  centre : Nb J z w

namespace EdgeClosure

private theorem parts (m : EdgeClosure G J B z w) {v : V} (hv : v ∈ supp J) :
    v = z ∨ v = w ∨ v ∈ B := by
  simpa only [m.support, Finset.mem_insert] using hv

private theorem old_edges (m : EdgeClosure G J B z w) (S : Finset V) :
    cut (inside G B) (S ∩ B) ⊆ cut J S := by
  intro e he
  obtain ⟨h, different⟩ := mem_cut.1 he
  rw [← m.old_arcs] at h
  obtain ⟨edge, ha, hb⟩ := mem_inside.1 h
  exact mem_cut.2 ⟨edge, by simpa only [Finset.mem_inter, ha, hb, and_true] using different⟩

private theorem count_centre (m : EdgeClosure G J B z w) {S : Finset V}
    (hz : z ∈ S) (hw : w ∉ S) (two : 2 ≤ (cut (inside G B) (S ∩ B)).card) :
    3 ≤ (cut J S).card := by
  obtain ⟨e, crossing, extra⟩ :
      ∃ e ∈ cut J S, e ∉ cut (inside G B) (S ∩ B) := by
    rcases m.centre with arc | arc
    · refine ⟨(z, w), mem_cut.2 ⟨arc, fun eq => hw (eq.1 hz)⟩, fun h => ?_⟩
      exact m.fresh_z (mem_inside.1 (mem_cut.1 h).1).2.1
    · refine ⟨(w, z), mem_cut.2 ⟨arc, fun eq => hw (eq.2 hz)⟩, fun h => ?_⟩
      exact m.fresh_w (mem_inside.1 (mem_cut.1 h).1).2.1
  have cap := Finset.card_le_card (Finset.insert_subset crossing (m.old_edges S))
  rw [Finset.card_insert_of_notMem extra] at cap
  omega

private theorem split_shore (m : EdgeClosure G J (supp G \ X) z w)
    (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : 3 ≤ (supp G \ X).card) (four : (cut G X).card = 4)
    {S : Finset V} (ss : S ⊆ supp J) (s₂ : 2 ≤ S.card) (t₂ : 2 ≤ (supp J \ S).card)
    (hz : z ∈ S) (hw : w ∉ S) : 3 ≤ (cut J S).card := by
  obtain ⟨v, hs, nv⟩ := Finset.exists_mem_ne s₂ z
  have vw : v ≠ w := fun eq => hw (eq ▸ hs)
  have vb := ((m.parts (ss hs)).resolve_left nv).resolve_left vw
  obtain ⟨u, ht, nu⟩ := Finset.exists_mem_ne t₂ w
  have uz : u ≠ z := fun eq => (Finset.mem_sdiff.1 ht).2 (eq ▸ hz)
  have ub := ((m.parts (Finset.mem_sdiff.1 ht).1).resolve_left uz).resolve_left nu
  apply m.count_centre hz hw
  apply h.fourPole_exterior_two sub large room four
  · exact (Finset.ssubset_iff_of_subset Finset.inter_subset_right).2
      ⟨u, ub, fun hit => (Finset.mem_sdiff.1 ht).2 (Finset.mem_inter.1 hit).1⟩
  · exact ⟨v, Finset.mem_inter.2 ⟨hs, vb⟩⟩

private theorem old_shore (m : EdgeClosure G J (supp G \ X) z w) (h : C4C G)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) {S : Finset V} (ss : S ⊆ supp J)
    (hn : S.Nonempty) (hz : z ∉ S) (hw : w ∉ S) : 3 ≤ (cut J S).card := by
  have old : S ⊆ supp G \ X := fun v hv =>
    ((m.parts (ss hv)).resolve_left (fun eq => hz (eq ▸ hv))).resolve_left (fun eq => hw (eq ▸ hv))
  have lower := (h.cut_bounds_away sub large old hn).1
  have orig := cubic_cut (A := G) (X := S) fun v hv => h.cubic v (Finset.mem_sdiff.1 (old hv)).1
  have replaced := cubic_cut (A := J) (X := S) fun v hv => m.cubic v (ss hv)
  rw [inside_eq_under_agreement m.old_arcs old] at replaced
  omega

/-- All nontrivial cuts of the replacement have size at least three, including
when the substituted cubic graph has a nontrivial cut of size exactly three. -/
theorem three (m : EdgeClosure G J (supp G \ X) z w) (h : C4C G)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) (room : 3 ≤ (supp G \ X).card)
    (four : (cut G X).card = 4) :
    ∀ S ⊂ supp J, S.Nonempty → 3 ≤ (cut J S).card := by
  intro S proper hn
  have ss := (Finset.ssubset_iff_subset_ne.1 proper).1
  let T := supp J \ S
  have tt : T ⊆ supp J := Finset.sdiff_subset
  have tnon : T.Nonempty := Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card proper)
  have flip : cut J T = cut J S := cut_compl
  have singleton {U : Finset V} (inc : U ⊆ supp J) (nonempty : U.Nonempty) (small : U.card ≤ 1) :
      3 ≤ (cut J U).card := by
    have := Finset.card_pos.2 nonempty
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by omega : U.card = 1)
    rw [cut_singleton m.oriented, m.cubic u (inc (Finset.mem_singleton_self u))]
  by_cases s₂ : 2 ≤ S.card
  · by_cases t₂ : 2 ≤ T.card
    · have zg := m.centre.left_mem
      by_cases zs : z ∈ S
      · by_cases ws : w ∈ S
        · rw [← flip]
          exact m.old_shore h sub large tt tnon (fun ht => (Finset.mem_sdiff.1 ht).2 zs)
            (fun ht => (Finset.mem_sdiff.1 ht).2 ws)
        · exact m.split_shore h sub large room four ss s₂ t₂ zs ws
      · by_cases ws : w ∈ S
        · have back : supp J \ T = S := Finset.sdiff_sdiff_eq_self ss
          rw [← flip]
          exact m.split_shore h sub large room four tt t₂ (back ▸ s₂) (Finset.mem_sdiff.2 ⟨zg, zs⟩)
            (fun ht => (Finset.mem_sdiff.1 ht).2 ws)
        · exact m.old_shore h sub large ss hn zs ws
    · rw [← flip]
      exact singleton tt tnon (by omega)
  · exact singleton ss hn (by omega)

end EdgeClosure
end Seven
