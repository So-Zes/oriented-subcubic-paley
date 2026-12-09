module

public import Draft.Core.ClusterCrossing

@[expose] public section

/-!
# Distinct obstructions on one support exchange a single arc

The shared vertex set is isolated. Its induced arc set is obtained from
either obstruction by adding its unique missing arc. In each obstruction
the endpoints of its missing arc have degree exactly two.
-/

namespace Seven.Completion

open Finset

variable {H S T C : ArcPin.ArcSet}

structure Exchange (S T C : ArcPin.ArcSet) where
  extra : ℕ × ℕ
  removed : ℕ × ℕ
  extra_new : extra ∉ S
  removed_new : removed ∉ T
  in_second : extra ∈ T
  in_first : removed ∈ S
  first_eq : C = insert extra S
  second_eq : C = insert removed T

theorem Exchange.distinct (E : Exchange S T C) : E.extra ≠ E.removed :=
  fun eq => E.extra_new (eq.symm ▸ E.in_first)

private theorem of_spanning (bound : ObstructionAttachment) (noMap : Stmt.ObstructionNoMap)
    (first : Obstruction S) (second : Obstruction T) (sH : S ⊆ H) (tH : T ⊆ H)
    (o : Oriented H) (d : Subcubic H) (span : supp S = supp T) (ne : S ≠ T) :
    ∃ e, e ∉ S ∧ e ∈ T ∧ inside H (supp S) = insert e S ∧ cut H (supp S) = ∅ := by
  have tInside : T ⊆ inside H (supp S) := fun _ he => mem_inside.2
    ⟨tH he,span.symm ▸ fst_mem_supp he,span.symm ▸ snd_mem_supp he⟩
  have proper : ¬ T ⊆ S := fun le => ne (first.eq_of_subset second le noMap).symm
  rcases inside_shore bound first sH o d with eq | ⟨e,out,eq,isolated⟩
  · exact (proper (eq ▸ tInside)).elim
  · refine ⟨e,out,?_,eq,isolated⟩
    by_contra absent
    apply proper
    intro t ht
    have edge : t ∈ insert e S := eq ▸ tInside ht
    exact (mem_insert.1 edge).resolve_left (fun hit => absent (hit ▸ ht))

theorem exchange (bound : ObstructionAttachment) (noMap : Stmt.ObstructionNoMap)
    (first : Obstruction S) (second : Obstruction T) (sH : S ⊆ H) (tH : T ⊆ H)
    (o : Oriented H) (d : Subcubic H) (span : supp S = supp T) (ne : S ≠ T) :
    Nonempty (Exchange S T (inside H (supp S))) ∧ cut H (supp S) = ∅ := by
  obtain ⟨e,absent,inT,r,zero⟩ := of_spanning bound noMap first second sH tH o d span ne
  obtain ⟨f,missing,inS,l,_⟩ := of_spanning bound noMap second first tH sH o d span.symm ne.symm
  exact ⟨⟨⟨e,f,absent,missing,inT,inS,r,span.symm ▸ l⟩⟩,zero⟩

theorem Exchange.endpoint_rooms (E : Exchange S T C) (d : Subcubic C) :
    (deg S E.extra.1 ≤ 2 ∧ deg S E.extra.2 ≤ 2) ∧
    (deg T E.removed.1 ≤ 2 ∧ deg T E.removed.2 ≤ 2) := by
  have room {Z : ArcPin.ArcSet} {a : ℕ × ℕ} (present : C = insert a Z) (fresh : a ∉ Z) :
      deg Z a.1 ≤ 2 ∧ deg Z a.2 ≤ 2 := by
    rcases a with ⟨x,y⟩
    have px := d x
    have py := d y
    rw [present,deg_insert fresh] at px py
    simp only [ite_true,eq_self] at px py
    change deg Z x ≤ 2 ∧ deg Z y ≤ 2
    exact ⟨by omega,by omega⟩
  exact ⟨room E.first_eq E.extra_new,room E.second_eq E.removed_new⟩

theorem Exchange.no_old (E : Exchange S T C) (o : Oriented C) : ¬ Nb S E.extra.1 E.extra.2 := by
  have inC : E.extra ∈ C := E.first_eq.ge (mem_insert_self E.extra S)
  have sub : S ⊆ C := (subset_insert E.extra S).trans E.first_eq.ge
  rintro (same | opposite)
  · exact E.extra_new same
  · exact o _ _ inC (sub opposite)

end Seven.Completion
