module

public import Draft.Core.PinPullback
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Named, signed ports of a two-edge cut

The inside endpoint determines the sign of a crossing arc. In a subcubic
supergraph of a minimum-degree-two shore graph the two inside endpoints
are distinct, and each has room for one more incidence in the shore graph.
-/

namespace Seven

open Finset

structure CutPorts (T : ArcPin.ArcSet) (X : Finset ℕ) where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  s : Bool
  t : Bool
  aIn : a ∈ X
  bIn : b ∈ X
  pOut : p ∉ X
  qOut : q ∉ X
  first : SArc T s a p
  second : SArc T t b q
  different : ArcPin.leg a p s ≠ ArcPin.leg b q t
  cover : ∀ u ∈ X, ∀ w, w ∉ X → ∀ r, SArc T r u w →
    (r = s ∧ u = a ∧ w = p) ∨ (r = t ∧ u = b ∧ w = q)

namespace CutPorts

variable {H S T : ArcPin.ArcSet} {X : Finset ℕ}

private theorem coordinates {e : ℕ × ℕ} (he : e ∈ cut T X) :
    ∃ a p s, a ∈ X ∧ p ∉ X ∧ SArc T s a p ∧ ArcPin.leg a p s = e := by
  rcases e with ⟨u,v⟩
  obtain ⟨edge,cross⟩ := mem_cut.1 he
  by_cases inU : u ∈ X
  · exact ⟨u,v,true,inU,fun inV => cross (iff_of_true inU inV),sarc_true.2 edge,rfl⟩
  · have inV : v ∈ X := by by_contra hv; exact cross (iff_of_false inU hv)
    exact ⟨v,u,false,inV,inU,sarc_false.2 edge,rfl⟩

private theorem cross_leg {u w : ℕ} {r : Bool} (hu : u ∈ X) (hw : w ∉ X) (edge : SArc T r u w) :
    ArcPin.leg u w r ∈ cut T X := by
  cases r
  · exact mem_cut.2 ⟨sarc_false.1 edge,fun h => hw (h.2 hu)⟩
  · exact mem_cut.2 ⟨sarc_true.1 edge,fun h => hw (h.1 hu)⟩

private theorem unique_leg {u a w p : ℕ} {r s : Bool} (hu : u ∈ X) (hw : w ∉ X)
    (ha : a ∈ X) (hp : p ∉ X) (same : ArcPin.leg u w r = ArcPin.leg a p s) :
    r = s ∧ u = a ∧ w = p := by
  cases r <;> cases s <;> simp [ArcPin.leg] at same ⊢ <;> grind

theorem of_card_two (size : (cut T X).card = 2) : Nonempty (CutPorts T X) := by
  obtain ⟨e,f,ef,pair⟩ := card_eq_two.1 size
  have eIn : e ∈ cut T X := pair.symm ▸ mem_insert_self ..
  have fIn : f ∈ cut T X := pair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨a,p,s,aIn,pOut,first,ae⟩ := coordinates eIn
  obtain ⟨b,q,t,bIn,qOut,second,bf⟩ := coordinates fIn
  refine ⟨⟨a,b,p,q,s,t,aIn,bIn,pOut,qOut,first,second,?_,?_⟩⟩
  · simpa only [ae,bf] using ef
  · intro u hu w hw r edge
    have where_ := cross_leg hu hw edge
    rw [pair,mem_insert,mem_singleton] at where_
    exact where_.elim (fun h => Or.inl (unique_leg hu hw aIn pOut (h.trans ae.symm)))
      (fun h => Or.inr (unique_leg hu hw bIn qOut (h.trans bf.symm)))

private theorem capacity {x y : ℕ} (sH : S ⊆ H) (o : Oriented H) (d : Subcubic H)
    (extra : Nb H x y) (outside : y ∉ supp S) : deg S x ≤ 2 := by
  have inc : nbs S x ⊆ nbs H x := fun _ hw => mem_nbs.2 ((mem_nbs.1 hw).mono sH)
  have strict : nbs S x ⊂ nbs H x := lt_of_le_of_ne inc fun eq =>
    outside (mem_nbs.1 (eq.symm ▸ mem_nbs.2 extra)).right_mem
  have less := card_lt_card strict
  have bound := d x
  rw [deg_eq_card_nbs o] at bound
  rw [deg_eq_card_nbs (o.mono sH)]
  omega

theorem thin (P : CutPorts T (supp S)) (tH : T ⊆ H) (sH : S ⊆ H) (o : Oriented H) (d : Subcubic H)
    (minDegree : 2 ≤ deg S P.a) : P.a ≠ P.b ∧ deg S P.a ≤ 2 ∧ deg S P.b ≤ 2 := by
  have ap := P.first.nb.mono tH
  have bq := P.second.nb.mono tH
  refine ⟨?_,capacity sH o d ap P.pOut,capacity sH o d bq P.qOut⟩
  intro ab
  have aq : Nb H P.a P.q := ab.symm ▸ bq
  have pq : P.p ≠ P.q := by
    intro same
    have ed : SArc T P.t P.a P.p := ab.symm ▸ same.symm ▸ P.second
    have st := P.first.unique (o.mono tH) ed
    exact P.different (by rw [ab,same,st])
  have pOff : P.p ∉ nbs S P.a := fun h => P.pOut (mem_nbs.1 h).right_mem
  have qOff : P.q ∉ nbs S P.a := fun h => P.qOut (mem_nbs.1 h).right_mem
  have bound : insert P.p (insert P.q (nbs S P.a)) ⊆ nbs H P.a := by
    apply insert_subset (mem_nbs.2 ap)
    exact insert_subset (mem_nbs.2 aq) fun _ h => mem_nbs.2 ((mem_nbs.1 h).mono sH)
  have k := card_le_card bound
  rw [card_insert_of_notMem (by simpa [pq] using pOff),card_insert_of_notMem qOff] at k
  rw [deg_eq_card_nbs (o.mono sH)] at minDegree
  have upper := d P.a
  rw [deg_eq_card_nbs o] at upper
  omega

end CutPorts
end Seven
