module

public import Draft.Core.OneArcFourPole
public import Draft.Core.SquarePorts

@[expose] public section

/-!
# A directed request between ports with a common exterior neighbour

The two marked ends of the punctured six-vertex model have two disjoint
pairs of neighbours. Each pair already fills the two exterior slots
available at that port. Hence a common neighbour in the exterior rules
out the model. A reversed requested arc would instead give a triangle.
-/

namespace Seven
namespace PairTable

private theorem four_neighbours : ∀ (s r t : Bool) (e : Edge), e ∈ rim s →
    let A := (four s r true t true).toFinset.erase e
    ∃ p q u v : Fin 8, [p,q,u,v].Nodup ∧ Nb A e.1 p ∧ Nb A e.1 q ∧ Nb A e.2 u ∧ Nb A e.2 v := by
  decide +kernel

private theorem rim_sub : ∀ s r t, (rim s).toFinset ⊆ (four s r true t true).toFinset := by
  decide +kernel

private theorem only_two {A : Finset (ℕ × ℕ)} {v p q : ℕ} (o : Oriented A)
    (bound : deg A v ≤ 2) (pq : p ≠ q) (vp : Nb A v p) (vq : Nb A v q) :
    ∀ w, Nb A v w → w = p ∨ w = q := by
  have both : {p,q} ⊆ nbs A v := Finset.insert_subset (mem_nbs.2 vp) (Finset.singleton_subset_iff.2 (mem_nbs.2 vq))
  have eq := Finset.eq_of_subset_of_card_le both (by simpa [pq,← deg_eq_card_nbs o] using bound)
  intro w vw
  have memb := mem_nbs.2 vw
  rw [← eq] at memb
  simpa using memb

theorem BetaRim.no_common {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {a b : ℕ}
    (rimmed : BetaRim G X (a,b)) (h : C4C G) (ha : OuterAt G X a) (hb : OuterAt G X b) :
    ∀ w, Nb (del G X) a w → ¬ Nb (del G X) b w := by
  obtain ⟨s,r,t,g,hg,marked,sites,_,_,insideEq⟩ := rimmed
  rw [arcsOf_eq_ren] at marked
  obtain ⟨e,mem,named⟩ := mem_ren.1 marked
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj named
  let A := (four s r true t true).toFinset
  have he : e ∈ A := rim_sub s r t mem
  have inc : Seven.ren g (A.erase e) ⊆ del G X := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := mem_ren.1 hd
    have hA := Finset.mem_of_mem_erase hk
    have eqn : (g k.1,g k.2) ≠ (g e.1,g e.2) := fun eq =>
      (Finset.mem_erase.1 hk).1 (injOn_arcs hg hA he eq)
    have inside : (g k.1,g k.2) ∈ inside G (supp (Seven.ren g A)) := by
      rw [insideEq]
      exact Finset.mem_erase.2 ⟨eqn,map_mem_ren hA⟩
    obtain ⟨edge,one,two⟩ := mem_inside.1 inside
    exact mem_del.2 ⟨edge,(Finset.mem_sdiff.1 (sites one)).2,(Finset.mem_sdiff.1 (sites two)).2⟩
  obtain ⟨p,q,u,v,separate,ap,aq,bu,bv⟩ := four_neighbours s r t e (List.mem_toFinset.1 mem)
  have inj {x y : Fin 8} (hx : x ∈ supp (A.erase e)) (hy : y ∈ supp (A.erase e)) (ne : x ≠ y) :
      g x ≠ g y := fun eq => ne (hg (supp_mono (Finset.erase_subset _ _) hx)
        (supp_mono (Finset.erase_subset _ _) hy) eq)
  have distinct : (p ≠ q ∧ p ≠ u ∧ p ≠ v) ∧ (q ≠ u ∧ q ≠ v) ∧ u ≠ v := by
    simpa [List.nodup_cons,not_or] using separate
  obtain ⟨⟨pq,pu,pv⟩,⟨qu,qv⟩,uv⟩ := distinct
  have sub := subcubic_of_supp fun w hw => (h.cubic w hw).le
  have bound {x} (outer : OuterAt G X x) : deg (del G X) x ≤ 2 := by
    obtain ⟨away,k,hk,n⟩ := outer
    exact deg_del_le_two h.oriented sub away hk n
  have l := only_two (h.oriented.del X) (bound ha) (inj ap.right_mem aq.right_mem pq)
    ((ap.ren (g := g)).mono inc) ((aq.ren (g := g)).mono inc)
  have t := only_two (h.oriented.del X) (bound hb) (inj bu.right_mem bv.right_mem uv)
    ((bu.ren (g := g)).mono inc) ((bv.ren (g := g)).mono inc)
  intro w aw bw
  rcases l w aw with rfl | rfl
  · exact (t _ bw).elim (inj ap.right_mem bu.right_mem pu) (inj ap.right_mem bv.right_mem pv)
  · exact (t _ bw).elim (inj aq.right_mem bu.right_mem qu) (inj aq.right_mem bv.right_mem qv)

end PairTable

theorem CoreFailure.arc_of_common {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) {X : Finset ℕ} (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    {p q w : ℕ} (hp : OuterAt G X p) (hq : OuterAt G X q) (ne : p ≠ q)
    (pw : Nb (del G X) p w) (qw : Nb (del G X) q w) :
    ∃ f, QMap (del G X) f ∧ paley (f p) (f q) := by
  rcases h.fourPole_one_arc s sound sub large hp hq ne with map | reverse | rim
  · exact map
  · have ten := h.ten
    have order := h.order
    exact (h.graph.no_triangle (by omega) p w q (nb_del.1 pw).1 (nb_del.1 qw).1.symm (Or.inr reverse)).elim
  · exact (rim.no_common h.graph hp hq w pw qw).elim

end Seven
