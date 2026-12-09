module

public import Draft.Core.MoveDegree
public import Draft.Parts.Arcs.Chains

@[expose] public section

/-!
# An obstruction avoids a repeated shore arc

At both ends of a repeated shore arc the ambient degree is at most two.
Every vertex of an obstruction has three neighbours or sits on a square
with two further common neighbours of its two adjacent vertices.
-/

namespace Seven

open Finset

private theorem two_slots {G : ArcPin.ArcSet} (o : Oriented G) {x a b c : ℕ} (degree : deg G x ≤ 2)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (xa : Nb G x a) (xb : Nb G x b) (xc : Nb G x c) : False := by
  have lower := Finset.two_lt_card.2 ⟨a,mem_nbs.2 xa,b,mem_nbs.2 xb,c,mem_nbs.2 xc,ab,ac,bc⟩
  rw [deg_eq_card_nbs o] at degree
  omega

/-- Two vertices of degree at most two cannot be adjacent in any obstruction. -/
theorem Obstruction.no_two_slots {G S : ArcPin.ArcSet} {u w : ℕ} (bad : Obstruction S) (sub : S ⊆ G)
    (o : Oriented G) (du : deg G u ≤ 2) (dw : deg G w ≤ 2) : ¬ Nb S u w := by
  intro uw
  rcases bad.inner u uw.left_mem with ⟨a,b,c,ab,ac,bc,ua,ub,uc⟩ | ⟨i,j,p,q,ij,pq,pu,qu,ui,uj,ip,jp,iq,jq⟩
  · exact two_slots o du ab ac bc (ua.mono sub) (ub.mono sub) (uc.mono sub)
  · have cover : w=i ∨ w=j := by
      by_contra! outside
      exact two_slots o du ij outside.1.symm outside.2.symm (ui.mono sub) (uj.mono sub) (uw.mono sub)
    rcases cover with rfl | rfl
    · exact two_slots o dw pu.symm qu.symm pq (ui.symm.mono sub) (ip.mono sub) (iq.mono sub)
    · exact two_slots o dw pu.symm qu.symm pq (uj.symm.mono sub) (jp.mono sub) (jq.mono sub)

/-- Two physical moves yielding one shore arc cannot be used by a member of the obstruction family. -/
theorem MoveFamily.parallel_no_obstruction {G S : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)
    {m t : LegMove} (hm : m ∈ F.moves) (ht : t ∈ F.moves) (ne : m ≠ t) (same : m.old=t.old)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) (bad : Obstruction S) (sub : S ⊆ F.graph) :
    m.old ∉ S := by
  intro edge
  obtain ⟨left,right⟩ := F.parallel hm ht ne same o legal
  have da := d m.left
  have db := d m.right
  exact bad.no_two_slots sub legal (by omega : deg F.graph m.right ≤ 2) (by omega : deg F.graph m.left ≤ 2)
    (Nb.of_mem edge)

end Seven
