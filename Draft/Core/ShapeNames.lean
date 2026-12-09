module

public import Draft.Core.PairTable

@[expose] public section

/-!
# Names for the elementary and sporadic obstructions

A list of distinct natural names extends to an injection on the model
vertices by putting the unused names beyond its maximum. A closing path
has either one arc or two. Its orientation and length are independent.
-/

namespace Seven
namespace PairTable

def names (vs : List ℕ) (i : Fin 8) : ℕ :=
  if h : i.val < vs.length then vs[i.val] else vs.toFinset.sup id + 1 + i.val

theorem names_injective {vs : List ℕ} (d : vs.Nodup) : Function.Injective (names vs) := by
  intro i j e
  have bound (k : ℕ) (h : k < vs.length) : vs[k] ≤ vs.toFinset.sup id :=
    Finset.le_sup (f := id) (List.mem_toFinset.2 (List.getElem_mem h))
  unfold names at e
  split at e <;> rename_i hi <;> split at e <;> rename_i hj
  · exact Fin.ext (d.getElem_inj_iff.1 e)
  · have := bound i.val hi
    omega
  · have := bound j.val hj
    omega
  · exact Fin.ext (Nat.add_left_cancel e)

theorem arcs_append {V W : Type*} [DecidableEq V] (g : W → V) (a b : List (W × W)) :
    arcsOf g (a ++ b) = arcsOf g a ∪ arcsOf g b := by simp [arcsOf]

theorem arcs_closing {V W : Type*} [DecidableEq V] (g : W → V) (x y z : W) (r l : Bool) :
    arcsOf g (closing x y z r l) = (closing (g x) (g y) (g z) r l).toFinset := by
  cases r <;> cases l <;> rfl

theorem arcs_diamond (g : Fin 8 → ℕ) (r l : Bool) :
    arcsOf g (diamond r l) =
      {(g 2,g 0),(g 2,g 1),(g 0,g 3),(g 1,g 3),(g 2,g 3)} ∪
        (closing (g 0) (g 1) (g 4) r l).toFinset := by
  rw [diamond, arcs_append, arcs_closing]
  simp [arcsOf]

theorem arcs_four (g : Fin 8 → ℕ) (s r l t k : Bool) :
    arcsOf g (four (!s) r l t k) =
      square s (g 0) (g 1) (g 2) (g 3) ∪ (closing (g 0) (g 1) (g 4) r l).toFinset ∪
      (closing (g 2) (g 3) (g 5) t k).toFinset := by
  rw [four, arcs_append, arcs_append, arcs_closing, arcs_closing]
  cases s <;> simp [arcsOf, square]

inductive Shape : List Edge → Prop
  | gamma (r l : Bool) : Shape (diamond r l)
  | square (s r l t k : Bool) : Shape (four s r l t k)
  | spor (l : List Edge) (h : l ∈ sporadic) : Shape l
  | reversed (l : List Edge) (h : l ∈ sporadic) : Shape (l.map Prod.swap)

def Copy (l : List Edge) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ g : Fin 8 → ℕ, Set.InjOn g ↑(supp l.toFinset) ∧ S = arcsOf g l

theorem Shape.pair_check {l : List Edge} (h : Shape l) :
    check l = true ∨ l = exceptional ∨ l = exceptional.map Prod.swap := by
  have spor (k : List Edge) (hk : k ∈ sporadic) :
      k = exceptional ∨ check k = true ∧ check (k.map Prod.swap) = true := by
    have t := List.all_eq_true.1 sporadics_checked k hk
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using t
  cases h with
  | gamma r l => exact Or.inl (diamonds_checked r l)
  | square s r l t k => exact Or.inl (squares_checked s r l t k)
  | spor _ hk =>
    exact (spor _ hk).elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inl e.1)
  | reversed k hk =>
    exact (spor k hk).elim (fun e => Or.inr (Or.inr (congrArg (List.map Prod.swap) e)))
      (fun e => Or.inl e.2)

end PairTable
end Seven
