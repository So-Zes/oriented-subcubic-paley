module

public import Draft.Core.OverlapCorners

@[expose] public section

/-!
# Saturation of six vertices at meeting tip frames

Once an opposite square pair meets a neighbour of the second free tip,
both pairs coincide. Filling the missing edge gives all nine edges of a
complete bipartite graph, and subcubicity closes its six vertices.
-/

namespace Seven

open Finset

structure BicliqueFrame (C : ArcPin.ArcSet) where
  z : ℕ
  r : ℕ
  t : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  names : [z,r,t,w,a,b].Nodup
  cross : ∀ x ∈ ({z,r,t} : Finset ℕ), ∀ y ∈ ({w,a,b} : Finset ℕ), Nb C x y

namespace BicliqueFrame

variable {C : ArcPin.ArcSet} (B : BicliqueFrame C)

def sites : Finset ℕ := {B.z,B.r,B.t} ∪ {B.w,B.a,B.b}

theorem saturated (o : Oriented C) (d : Subcubic C) {x y : ℕ} (hx : x ∈ B.sites)
    (edge : Nb C x y) : y ∈ B.sites := by
  have nd := B.names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  rcases mem_union.1 hx with left | right
  · have star := star_of_three o (d x) (by grind : B.w ≠ B.a) (by grind : B.w ≠ B.b)
      (by grind : B.a ≠ B.b) (B.cross x left B.w (by simp)) (B.cross x left B.a (by simp))
      (B.cross x left B.b (by simp))
    exact mem_union_right _ (by simpa using (star.nb y).1 edge)
  · have star := star_of_three o (d x) (by grind : B.z ≠ B.r) (by grind : B.z ≠ B.t)
      (by grind : B.r ≠ B.t) (B.cross B.z (by simp) x right).symm (B.cross B.r (by simp) x right).symm
      (B.cross B.t (by simp) x right).symm
    exact mem_union_left _ (by simpa using (star.nb y).1 edge)

theorem support_of_closed {S : ArcPin.ArcSet} (bad : Obstruction S) (noMap : Stmt.ObstructionNoMap)
    (sub : S ⊆ C) (o : Oriented C) (d : Subcubic C) {z : ℕ} (start : z ∈ supp S)
    (present : z ∈ B.sites) : supp S ⊆ B.sites := by
  intro v hv
  by_contra out
  have two := bad.cut_at_least_two noMap start present hv out
  have empty : cut S B.sites = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro ⟨x,y⟩ he
    obtain ⟨arc,different⟩ := mem_cut.1 he
    have nb := Nb.of_mem (sub arc)
    exact different ⟨fun hx => B.saturated o d hx nb,fun hy => B.saturated o d hy nb.symm⟩
  simp [empty] at two

theorem inside_support : B.sites ⊆ supp C := by
  intro v hv
  rcases mem_union.1 hv with l | r
  · exact (B.cross v l B.w (by simp)).left_mem
  · exact (B.cross B.z (by simp) v r).right_mem

end BicliqueFrame

namespace TipFrame

variable {S : ArcPin.ArcSet} {z w : ℕ} (F : TipFrame S z) (J : TipFrame S w)

private theorem far_pairs (new : ¬ Nb S z w) (meet : F.MeetFar J) :
    ∀ p, (p = F.r ∨ p = F.t) ↔ p = J.a ∨ p = J.b := by
  have link {x} (hx : x = F.r ∨ x = F.t) : Nb S x F.a ∧ Nb S x F.b := by
    rcases hx with rfl | rfl
    · exact ⟨F.first.nb₂.symm,F.second.nb₂.symm⟩
    · exact ⟨F.first.nb₃.symm,F.second.nb₃.symm⟩
  have extend {x y} (hx : x = F.r ∨ x = F.t) (s : Star S x w J.r J.t)
      (v : Star S y w J.r J.t) (wy : Nb S w y) : y = F.r ∨ y = F.t := by
    have xa := (link hx).1
    have aw : F.a ≠ w := fun eq => new (eq ▸ F.near₁)
    have aa := ((s.nb _).1 xa).resolve_left aw
    have ya : Nb S F.a y := aa.elim (fun eq => eq.symm ▸ v.nb₂.symm) (fun eq => eq.symm ▸ v.nb₃.symm)
    have yz : y ≠ z := fun eq => new (eq ▸ wy.symm)
    exact ((F.first.nb y).1 ya).resolve_left yz
  obtain ⟨x,far,here⟩ := meet
  have both : (J.a = F.r ∨ J.a = F.t) ∧ (J.b = F.r ∨ J.b = F.t) := by
    rcases here with rfl | rfl
    · exact ⟨far,extend far J.first J.second J.near₂⟩
    · exact ⟨extend far J.second J.first J.near₁,far⟩
  have different := J.distinct
  intro p
  grind

theorem biclique (bad : Obstruction S) (noMap : Stmt.ObstructionNoMap) (o : Oriented S)
    (zw : z ≠ w) (new : ¬ Nb S z w) (roomZ : deg S z ≤ 2) (roomW : deg S w ≤ 2)
    (meet : F.MeetFar J) : Nonempty (BicliqueFrame (insert (z,w) S)) := by
  have away := F.far_away bad noMap o zw roomZ roomW
  have aw : F.a ≠ w := fun e => new (e ▸ F.near₁)
  have bw : F.b ≠ w := fun e => new (e ▸ F.near₂)
  have nd := F.nodup o
  have names : [z,F.r,F.t,w,F.a,F.b].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd ⊢
    grind
  have pair := F.far_pairs J new meet
  have rw' : Nb S F.r w := ((J.ends F.r).2 ((pair F.r).1 (Or.inl rfl))).symm
  have tw : Nb S F.t w := ((J.ends F.t).2 ((pair F.t).1 (Or.inr rfl))).symm
  refine ⟨⟨z,F.r,F.t,w,F.a,F.b,names,?_⟩⟩
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  exacts [Nb.of_mem (mem_insert_self ..),F.near₁.mono (subset_insert ..),F.near₂.mono (subset_insert ..),
    rw'.mono (subset_insert ..),F.first.nb₂.symm.mono (subset_insert ..),F.second.nb₂.symm.mono (subset_insert ..),
    tw.mono (subset_insert ..),F.first.nb₃.symm.mono (subset_insert ..),F.second.nb₃.symm.mono (subset_insert ..)]

end TipFrame
end Seven
