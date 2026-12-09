module

public import Draft.Core.BlockingOrder

@[expose] public section

/-!
# Recolouring the cycle through a good-oriented run

Pin the predecessor of the final pure vertex to its third neighbour's label.
An optional blocking prefix precedes the two run arms. A second blocking
order leads back to the final vertex, whose two equal colours are preserved.
-/

namespace Seven
namespace RunColour

variable {G : Finset (ℕ × ℕ)} {f : ℕ → Fin 7}

/-- After colouring the first arm as a common successor of its two inputs,
the request `r → q` guarantees a distinct pair to interpolate at the second arm. -/
theorem restore_arms {u a b v q r : ℕ} {X : Finset ℕ} (o : Oriented G)
    (sa : Star G a u b q) (sb : Star G b v a r) (ua : (u,a) ∈ G) (qa : (q,a) ∈ G)
    (ab : (a,b) ∈ G) (br : (b,r) ∈ G) (hv : v ∈ X) (rq : paley (f r) (f q))
    (hf : QMap (del G (insert a (insert b X))) f) :
    ∃ g, QMap (del G X) g ∧ ∀ z, z ≠ a → z ≠ b → g z = f z := by
  obtain ⟨c, cu, cq⟩ := exists_common true (f u) (f q)
  have first := hf.extend o.not_nb_self c (fun w s hw aw => by
    rcases (sa.nb w).1 aw.nb with rfl | rfl | rfl
    · rw [aw.unique o (sarc_false.2 ua)]
      exact incident_false.2 (incident_true.1 cu)
    · exact False.elim (hw (Finset.mem_insert_self ..))
    · rw [aw.unique o (sarc_false.2 qa)]
      exact incident_false.2 (incident_true.1 cq))
  have different : c ≠ f r := fun eq => paley_asymm rq (eq ▸ incident_true.1 cq)
  obtain ⟨d, cd, dr⟩ := exists_mid_iff.2 different
  have second := first.extend o.not_nb_self d (fun w s hw bw => by
    rcases (sb.nb w).1 bw.nb with rfl | rfl | rfl
    · exact False.elim (hw hv)
    · rw [bw.unique o (sarc_false.2 ab), Function.update_self]
      exact incident_false.2 cd
    · rw [bw.unique o (sarc_true.2 br), Function.update_of_ne sb.bc.symm]
      exact incident_true.2 dr)
  refine ⟨_, second, fun z za zb => ?_⟩
  rw [Function.update_of_ne zb, Function.update_of_ne za]

/-- The vertices left to restore immediately after pinning the predecessor. -/
def remaining (p a b : ℕ) (before after : List ℕ) : Finset ℕ :=
  insert a (insert b ({p} ∪ after.toFinset)) ∪ before.toFinset

private theorem outside {p a b z : ℕ} {before after : List ℕ} (hz : z ∉ remaining p a b before after) :
    z ≠ a ∧ z ≠ b ∧ z ≠ p ∧ z ∉ after ∧ z ∉ before := by
  simp only [remaining, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    List.mem_toFinset, not_or] at hz
  exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2, hz.2⟩

/-- The two restoring orders cover `m=1` and `m=2` in §10.3. The former
has an empty prefix; the latter first restores the pure left site. All
three exterior labels are kept, even when vertices outside the patch coincide. -/
theorem maps_of_orders {u a b v q r x p t : ℕ} {before after : List ℕ} (o : Oriented G)
    (cubic : ∀ z ∈ supp G, deg G z = 3) (pure : Pure G p) (px : Nb G p x) (pt : Nb G p t)
    (sa : Star G a u b q) (sb : Star G b v a r) (ua : (u,a) ∈ G) (qa : (q,a) ∈ G)
    (ab : (a,b) ∈ G) (br : (b,r) ∈ G) (hv : v ∈ {p} ∪ after.toFinset)
    (prefix_order : BlockingOrder G (insert a (insert b ({p} ∪ after.toFinset))) before)
    (suffix_order : BlockingOrder G {p} after) (hx : x ∉ remaining p a b before after)
    (remote : ∀ z ∈ [q,r,t], z ≠ x ∧ z ∉ remaining p a b before after)
    (hf : QMap (del G (insert x (remaining p a b before after))) f) (rq : paley (f r) (f q))
    (pin : ∀ w s, w ∉ remaining p a b before after → SArc G s x w → incident s (f t) (f w)) :
    Maps G := by
  have start := hf.extend o.not_nb_self (f t) pin
  obtain ⟨g, hg, before_fixed⟩ := prefix_order.extend o cubic start
  have port {z : ℕ} (hz : z ∈ [q,r,t]) : g z = f z := by
    obtain ⟨zx, free⟩ := remote z hz
    rw [before_fixed z (outside free).2.2.2.2, Function.update_of_ne zx]
  have current : paley (g r) (g q) := by rw [port (by simp), port (by simp)]; exact rq
  obtain ⟨k, hk, arm_fixed⟩ := restore_arms o sa sb ua qa ab br hv current hg
  obtain ⟨m, hm, after_fixed⟩ := suffix_order.extend o cubic hk
  have fixed {z : ℕ} (hz : z ∉ remaining p a b before after) : m z = Function.update f x (f t) z := by
    obtain ⟨za, zb, _, ztail, zhead⟩ := outside hz
    rw [after_fixed z ztail, arm_fixed z za zb, before_fixed z zhead]
  obtain ⟨tx, free⟩ := remote t (by simp)
  have eq : m x = m t := by rw [fixed hx, fixed free, Function.update_self, Function.update_of_ne tx]
  obtain ⟨c, hc⟩ := hm.close_pure_pair o (cubic p px.left_mem) pure px pt tx.symm eq
  exact ⟨_, hc⟩

end RunColour
end Seven
