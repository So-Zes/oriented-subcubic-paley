module

public import Draft.Parts.Obst.TwoCut
public import Draft.Lemmas.L20i_ThreePath

@[expose] public section

/-!
# Vertices of degree two in the least graph

* `Least.deg_two_le`: every vertex has degree two or three.
* `Least.pass`: a vertex z of degree two is a pass vertex u → z → w, u ≠ w, and every map of A − z gives u and w
  the same label.  So u and w are not adjacent, and no other vertex of degree two has the neighbours u, w.
* `Least.two_not_adj`: two vertices of degree two are not adjacent.
-/
namespace Seven.Obst
open Seven

variable {A : Finset (ℕ × ℕ)}

theorem Least.nonempty (L : Least A) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact L.nomap maps_empty

theorem Least.two_le_deg (L : Least A) {v : ℕ} (hv : v ∈ supp A) : 2 ≤ deg A v := by
  obtain ⟨w, n⟩ := mem_supp.1 hv
  have := L.bridge (X := {v}) ⟨v, hv, by simp⟩ ⟨w, n.right_mem, by simpa using (L.ori.ne_of_nb n).symm⟩
  rwa [cut_singleton L.ori] at this

theorem Least.proper_del (L : Least A) {X : Finset ℕ} (h : ∃ v ∈ X, v ∈ supp A) : Maps (del A X) := by
  obtain ⟨v, hv, hs⟩ := h
  obtain ⟨w, n⟩ := mem_supp.1 hs
  apply L.proper _ del_subset
  rcases n with n | n
  · exact ne_of_mem_not_mem n fun m => (mem_del.1 m).2.1 hv
  · exact ne_of_mem_not_mem n fun m => (mem_del.1 m).2.2 hv

/-- a vertex of degree two -/
theorem Least.pass (L : Least A) {z : ℕ} (hz : deg A z = 2) :
    ∃ u w, u ≠ w ∧ (u, z) ∈ A ∧ (z, w) ∈ A ∧ (∀ x, Nb A z x ↔ x = u ∨ x = w) ∧
      ∀ f, QMap (del A {z}) f → f u = f w := by
  obtain ⟨a, b, ab, nb⟩ := exists_two L.ori hz
  have hzs : z ∈ supp A := by rw [← deg_pos]; omega
  obtain ⟨f0, hf0⟩ := L.proper_del (X := {z}) ⟨z, by simp, hzs⟩
  have na := (nb a).2 (Or.inl rfl)
  have nb' := (nb b).2 (Or.inr rfl)
  obtain ⟨r, hr⟩ := nb_iff_sarc.1 na
  obtain ⟨r', hr'⟩ := nb_iff_sarc.1 nb'
  have nl : ¬ Nb A z z := L.ori.not_nb_self
  by_cases e : r = r'
  · subst e
    exfalso
    obtain ⟨c, hc⟩ := QMap.extend_same (X := ∅) (A := A) (v := z) (by simpa using hf0) nl r (f0 a) (f0 b)
      (fun w _ n => by rcases (nb w).1 n with rfl | rfl; exact hr; exact hr')
      (fun w _ n => by rcases (nb w).1 n with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl) L.ori
    exact L.nomap ⟨_, by simpa using hc⟩
  -- one arc enters, one leaves
  have key : ∀ u w, u ≠ w → (u, z) ∈ A → (z, w) ∈ A → (∀ x, Nb A z x ↔ x = u ∨ x = w) →
      ∃ u w, u ≠ w ∧ (u, z) ∈ A ∧ (z, w) ∈ A ∧ (∀ x, Nb A z x ↔ x = u ∨ x = w) ∧
        ∀ f, QMap (del A {z}) f → f u = f w := by
    intro u w uw h1 h2 hn
    refine ⟨u, w, uw, h1, h2, hn, fun f hf => ?_⟩
    by_contra ne
    obtain ⟨c, p1, p2⟩ := exists_mid_iff.2 ne
    apply L.nomap
    refine ⟨_, hf.extend_last nl c fun x s m => ?_⟩
    rcases (hn x).1 m.nb with rfl | rfl
    · have : s = false := by
        by_contra hs; simp only [Bool.not_eq_false] at hs; subst hs; exact L.ori _ _ h1 m
      subst this; exact p1
    · have : s = true := by
        by_contra hs; simp only [Bool.not_eq_true] at hs; subst hs; exact L.ori _ _ h2 m
      subst this; exact p2
  cases r <;> cases r'
  · exact absurd rfl e
  · exact key a b ab hr hr' nb
  · exact key b a ab.symm hr' hr (fun x => by rw [nb]; tauto)
  · exact absurd rfl e

theorem Least.deg_two_le (L : Least A) {v : ℕ} (hv : v ∈ supp A) : deg A v = 2 ∨ deg A v = 3 := by
  have := L.two_le_deg hv; have := L.sub v; omega

/-- two vertices of degree two are not adjacent -/
theorem Least.two_not_adj (L : Least A) {z z' : ℕ} (hz : deg A z = 2) (hz' : deg A z' = 2) :
    ¬ Nb A z z' := by
  intro n
  obtain ⟨u, w, uw, h1, h2, hn, -⟩ := L.pass hz
  obtain ⟨u', w', uw', h1', h2', hn', -⟩ := L.pass hz'
  have zz : z ≠ z' := L.ori.ne_of_nb n
  -- the other neighbours
  obtain ⟨a, ha, hna⟩ : ∃ a, Nb A z a ∧ a ≠ z' ∧ ∀ x, Nb A z x → x = a ∨ x = z' := by
    rcases (hn z').1 n with rfl | rfl
    · exact ⟨w, Or.inl h2, uw.symm, fun x m => by rcases (hn x).1 m with rfl | rfl <;> simp⟩
    · exact ⟨u, Or.inr h1, uw, fun x m => by rcases (hn x).1 m with rfl | rfl <;> simp⟩
  obtain ⟨b, hb, hnb⟩ : ∃ b, Nb A z' b ∧ b ≠ z ∧ ∀ x, Nb A z' x → x = b ∨ x = z := by
    rcases (hn' z).1 n.symm with rfl | rfl
    · exact ⟨w', Or.inl h2', uw'.symm, fun x m => by rcases (hn' x).1 m with rfl | rfl <;> simp⟩
    · exact ⟨u', Or.inr h1', uw', fun x m => by rcases (hn' x).1 m with rfl | rfl <;> simp⟩
  have aS : a ≠ z := L.ori.ne_of_nb ha.symm
  have bS : b ≠ z' := L.ori.ne_of_nb hb.symm
  obtain ⟨f, hf⟩ := L.proper_del (X := {z, z'}) ⟨z, by simp, n.left_mem⟩
  obtain ⟨s1, k1⟩ := nb_iff_sarc.1 ha.symm
  obtain ⟨s2, k2⟩ := nb_iff_sarc.1 n
  obtain ⟨s3, k3⟩ := nb_iff_sarc.1 hb.symm
  obtain ⟨x, r, i1, i2, i3⟩ := paley_three_path (f a) (f b) s1 s2 s3
  apply L.nomap
  have h1 : QMap (del A {z'}) (Function.update f z x) := by
    have : insert z ({z'} : Finset ℕ) = {z, z'} := rfl
    refine QMap.extend (X := {z'}) (by rwa [this]) L.ori.not_nb_self x fun y s hy m => ?_
    rcases (hna.2 y m.nb) with rfl | rfl
    · rw [m.unique L.ori (k1.symm)]; exact incident_not.2 i1
    · simp at hy
  refine ⟨_, h1.extend_last L.ori.not_nb_self r fun y s m => ?_⟩
  rcases (hnb.2 y m.nb) with rfl | rfl
  · rw [m.unique L.ori k3.symm, Function.update_of_ne hnb.1]
    exact incident_not.2 i3
  · rw [m.unique L.ori k2.symm, Function.update_self]
    exact incident_not.2 i2

end Seven.Obst
