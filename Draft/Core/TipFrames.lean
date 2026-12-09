module

public import Draft.Core.ClusterCrossing
public import Draft.Core.RequestTips

@[expose] public section

/-!
# A complete local frame at a thin obstruction vertex

Its two old neighbours see the tip with opposite signs. Both have precisely
the same three neighbours: the tip and the other two vertices in its
square. All these facts refer to the actual ambient vertex names.
-/

namespace Seven

open Finset

structure TipFrame (S : ArcPin.ArcSet) (z : ℕ) where
  a : ℕ
  b : ℕ
  r : ℕ
  t : ℕ
  distinct : a ≠ b
  ends : ∀ w, Nb S z w ↔ w = a ∨ w = b
  mixed : dir S z a ≠ dir S z b
  first : Star S a z r t
  second : Star S b z r t

namespace TipFrame

variable {S : ArcPin.ArcSet} {z : ℕ}

theorem near₁ (F : TipFrame S z) : Nb S z F.a := (F.ends _).2 (Or.inl rfl)

theorem near₂ (F : TipFrame S z) : Nb S z F.b := (F.ends _).2 (Or.inr rfl)

def swap (F : TipFrame S z) : TipFrame S z where
  a := F.b
  b := F.a
  r := F.r
  t := F.t
  distinct := F.distinct.symm
  ends _ := (F.ends _).trans or_comm
  mixed := F.mixed.symm
  first := F.second
  second := F.first

def turn (F : TipFrame S z) : TipFrame S z where
  a := F.a
  b := F.b
  r := F.t
  t := F.r
  distinct := F.distinct
  ends := F.ends
  mixed := F.mixed
  first := F.first.swap
  second := F.second.swap

/-- The induced five vertices are all distinct. -/
theorem nodup (F : TipFrame S z) (o : Oriented S) : [z,F.a,F.b,F.r,F.t].Nodup := by
  have za := o.ne_of_nb F.near₁
  have zb := o.ne_of_nb F.near₂
  have ar := o.ne_of_nb F.first.nb₂
  have at' := o.ne_of_nb F.first.nb₃
  have br := o.ne_of_nb F.second.nb₂
  have bt := o.ne_of_nb F.second.nb₃
  simp [List.nodup_cons,za,zb,F.first.ab,F.first.ac,F.distinct,ar,at',br,bt,F.first.bc]

theorem of_obstruction (noMap : Stmt.ObstructionNoMap) (tips : ObstructionTipSquare)
    (bad : Obstruction S) (o : Oriented S) (d : Subcubic S) (here : z ∈ supp S) (room : deg S z ≤ 2) :
    Nonempty (TipFrame S z) := by
  have lower := bad.degree_at_least_two noMap o here
  have exactSize : (nbs S z).card = 2 := by rw [← deg_eq_card_nbs o]; omega
  obtain ⟨a,b,ab,neighbours⟩ := card_eq_two.1 exactSize
  have ends (w) : Nb S z w ↔ w = a ∨ w = b := by
    rw [← mem_nbs,neighbours,mem_insert,mem_singleton]
  have za := (ends a).2 (Or.inl rfl)
  have zb := (ends b).2 (Or.inr rfl)
  obtain ⟨r,t,rt,rz,tz,ar,br,at',bt⟩ := tips S bad z here a b fun w h => (ends w).1 h
  have mixed : dir S z a ≠ dir S z b := by
    intro same
    obtain ⟨f,hf⟩ := bad.maps_cut_del here (mem_singleton_self z)
    obtain ⟨p,left,right⟩ := exists_common' (dir S z a) (f a) (f b)
    apply noMap S bad
    refine ⟨_,hf.extend_last o.not_nb_self p fun w s h => ?_⟩
    rw [h.eq_dir o]
    rcases (ends w).1 h.nb with rfl | rfl
    · exact left
    · exact same ▸ right
  exact ⟨⟨a,b,r,t,ab,ends,mixed,star_of_three o (d a) rz.symm tz.symm rt za.symm ar at',
    star_of_three o (d b) rz.symm tz.symm rt zb.symm br bt⟩⟩

end TipFrame
end Seven
