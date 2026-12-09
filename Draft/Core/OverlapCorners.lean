module

public import Draft.Core.ChainCorners
public import Draft.Core.TipFrames
public import Draft.Core.TwinTips

@[expose] public section

/-!
# A replacement obstruction meets the opposite pair of a tip square

An old pass tip becomes adjacent to the other tip. The new obstruction
either keeps three neighbours there, which forces a same-sense square
through this added edge, or has just two neighbours and gives two square
corners opposite them directly.
-/

namespace Seven.TipFrame

open Finset

variable {S T : ArcPin.ArcSet} {z w : ℕ} (F : TipFrame S z) (J : TipFrame S w)

def MeetFar : Prop := ∃ v, (v = F.r ∨ v = F.t) ∧ (v = J.a ∨ v = J.b)

theorem far_away (bad : Obstruction S) (noMap : Stmt.ObstructionNoMap) (o : Oriented S)
    (zw : z ≠ w) (roomZ : deg S z ≤ 2) (roomW : deg S w ≤ 2) : w ≠ F.r ∧ w ≠ F.t := by
  have cannot (aw : Nb S w F.a) (bw : Nb S w F.b) : False :=
    noMap S bad (TwinTips.maps o zw F.distinct roomZ roomW F.near₁ F.near₂ aw bw
      (bad.maps_cut_del F.near₁.left_mem (mem_singleton_self z)) (bad.maps_cut_del aw.left_mem (mem_singleton_self w)))
  exact ⟨fun eq => cannot (eq.symm ▸ F.first.nb₂.symm) (eq.symm ▸ F.second.nb₂.symm),
    fun eq => cannot (eq.symm ▸ F.first.nb₃.symm) (eq.symm ▸ F.second.nb₃.symm)⟩

private theorem old_at {a b : ℕ} (az : a ≠ z) (aw : a ≠ w) (edge : Nb (insert (z,w) S) a b) :
    Nb S a b := by
  rcases nb_insert.1 edge with pair | pair | old
  · exact (az pair.1).elim
  · exact (aw pair.1).elim
  · exact old

private theorem old_at_w {b : ℕ} (zw : z ≠ w) (bz : b ≠ z) (edge : Nb (insert (z,w) S) w b) :
    Nb S w b := by
  rcases nb_insert.1 edge with pair | pair | old
  · exact (zw pair.1.symm).elim
  · exact (bz pair.2).elim
  · exact old

private theorem get_meeting {x u : ℕ} (o : Oriented S) (zw : z ≠ w) (new : ¬ Nb S z w)
    (near : Nb S z x) (uz : u ≠ z) (one : Nb (insert (z,w) S) w u)
    (two : Nb (insert (z,w) S) x u) : F.MeetFar J := by
  have xw : x ≠ w := fun e => new (e ▸ near)
  have old := old_at (o.ne_of_nb near).symm xw two
  have points : u = F.r ∨ u = F.t := by
    rcases (F.ends x).1 near with rfl | rfl
    · exact ((F.first.nb u).1 old).resolve_left uz
    · exact ((F.second.nb u).1 old).resolve_left uz
  exact ⟨u,points,(J.ends _).1 (old_at_w zw uz one)⟩

private theorem at_tip {y : ℕ} (zw : z ≠ w) (edge : Nb (insert (z,w) S) z y) :
    y = w ∨ Nb S z y := by
  rcases nb_insert.1 edge with pair | pair | old
  · exact Or.inl pair.2
  · exact (zw pair.1).elim
  · exact Or.inr old

private theorem no_triangle (o : Oriented S) (zw : z ≠ w) (new : ¬ Nb S z w)
    (far : w ≠ F.r ∧ w ≠ F.t) {x y : ℕ} (xy : x ≠ y)
    (zx : Nb (insert (z,w) S) z x) (zy : Nb (insert (z,w) S) z y)
    (tie : Nb (insert (z,w) S) x y) : False := by
  have noSide {i} (zi : Nb S z i) (wi : Nb (insert (z,w) S) w i) : False := by
    have iz := (o.ne_of_nb zi).symm
    have iw := (old_at_w zw iz wi).symm
    rcases (F.ends i).1 zi with rfl | rfl
    · rcases (F.first.nb w).1 iw with e | e | e
      exacts [zw e.symm,far.1 e,far.2 e]
    · rcases (F.second.nb w).1 iw with e | e | e
      exacts [zw e.symm,far.1 e,far.2 e]
  rcases at_tip zw zx with rfl | xx
  · rcases at_tip zw zy with same | yy
    · exact xy same.symm
    · exact noSide yy tie
  rcases at_tip zw zy with rfl | yy
  · exact noSide xx tie.symm
  have xw : x ≠ w := fun e => new (e ▸ xx)
  have old := old_at (o.ne_of_nb xx).symm xw tie
  have ab : ¬ Nb S F.a F.b := by
    intro h
    have d := F.nodup o
    have cases := (F.first.nb _).1 h
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
    grind
  rcases (F.ends _).1 xx with rfl | rfl <;> rcases (F.ends _).1 yy with rfl | rfl
  exacts [xy rfl,ab old,ab old.symm,xy rfl]

theorem meet_of_replacement (bad : Obstruction S) (other : Obstruction T)
    (noMap : Stmt.ObstructionNoMap) (tips : ObstructionTipSquare) (o : Oriented (insert (z,w) S))
    (sub : T ⊆ insert (z,w) S) (used : (z,w) ∈ T) (new : ¬ Nb S z w)
    (roomZ : deg S z ≤ 2) (roomW : deg S w ≤ 2) {l : ℕ} (lT : l ∈ supp T) (thin : deg T l ≤ 2) :
    F.MeetFar J := by
  have old : Oriented S := o.mono (subset_insert ..)
  have zw := o.ne_of_nb (Nb.of_mem (sub used))
  have bounds := F.far_away bad noMap old zw roomZ roomW
  have zT := (Nb.of_mem used).left_mem
  by_cases full : Three T z
  · rcases ChainCorner.of_obstruction other lT thin zT full with ⟨x,y,xy,zx,zy,tie⟩ |
      ⟨x,y,u,s,xy,uz,zx,zy,xu,yu⟩
    · exact (F.no_triangle old zw new bounds xy (zx.mono sub) (zy.mono sub) (tie.mono sub)).elim
    rcases at_tip zw (zx.nb.mono sub) with rfl | xx
    · have yy := (at_tip zw (zy.nb.mono sub)).resolve_left xy.symm
      exact F.get_meeting J old zw new yy uz (xu.mono sub) (yu.mono sub)
    rcases at_tip zw (zy.nb.mono sub) with rfl | yy
    · exact F.get_meeting J old zw new xx uz (yu.mono sub) (xu.mono sub)
    have sx := (zx.mono sub).unique o ((sarc_dir xx).mono (subset_insert ..))
    have sy := (zy.mono sub).unique o ((sarc_dir yy).mono (subset_insert ..))
    rcases (F.ends _).1 xx with rfl | rfl <;> rcases (F.ends _).1 yy with rfl | rfl
    exacts [(xy rfl).elim,(F.mixed (sx.symm.trans sy)).elim,(F.mixed (sy.symm.trans sx)).elim,(xy rfl).elim]
  · have limit : (nbs T z).card ≤ 2 := by
      by_contra! gt
      obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.1 gt
      exact full ⟨i,j,k,ij,ik,jk,mem_nbs.1 hi,mem_nbs.1 hj,mem_nbs.1 hk⟩
    have minDegree := other.degree_at_least_two noMap (o.mono sub) zT
    rw [deg_eq_card_nbs (o.mono sub)] at minDegree
    have card : (nbs T z).card = 2 := by omega
    obtain ⟨a,b,ab,pair⟩ := card_eq_two.1 card
    have only (i) : Nb T z i ↔ i = a ∨ i = b := by rw [← mem_nbs,pair,mem_insert,mem_singleton]
    obtain ⟨u,_,_,uz,_,au,bu,_,_⟩ := tips T other z zT a b fun i h => (only i).1 h
    rcases (only w).1 (Nb.of_mem used) with rfl | rfl
    · have near := (at_tip zw (((only b).2 (Or.inr rfl)).mono sub)).resolve_left ab.symm
      exact F.get_meeting J old zw new near uz (au.mono sub) (bu.mono sub)
    · have near := (at_tip zw (((only a).2 (Or.inl rfl)).mono sub)).resolve_left ab
      exact F.get_meeting J old zw new near uz (bu.mono sub) (au.mono sub)

end Seven.TipFrame
