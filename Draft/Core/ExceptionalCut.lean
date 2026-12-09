module

public import Draft.Core.PairTransfer
public import Draft.Core.ShapeNames
public import Draft.Core.FourPole
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# The exceptional cubic component

The only unclassified two-arc placements belong to one cubic eight-vertex
template and its reversal. Saturation in the augmented exterior forces all
the old cut edges at the component to lead into the deleted patch. Deleting
the two new arcs frees exactly four incidences.
-/

namespace Seven
namespace PairTable

def Exceptional (S : Finset (ℕ × ℕ)) : Prop :=
  Copy exceptional S ∨ Copy (exceptional.map Prod.swap) S

private theorem model_cubic {l : List Edge} {S : Finset (ℕ × ℕ)} (h : Copy l S)
    (c : ∀ u ∈ supp l.toFinset, deg l.toFinset u = 3) (o : (supp l.toFinset).card = 8) :
    (supp S).card = 8 ∧ ∀ v ∈ supp S, deg S v = 3 := by
  obtain ⟨g, inj, rfl⟩ := h
  rw [arcsOf_eq_ren]
  refine ⟨(card_supp_ren inj).trans o, ?_⟩
  intro v hv
  rw [supp_ren] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  exact (deg_ren inj hu).trans (c u hu)

theorem Exceptional.cubic {S : Finset (ℕ × ℕ)} (h : Exceptional S) :
    (supp S).card = 8 ∧ ∀ v ∈ supp S, deg S v = 3 := by
  rcases h with h | h <;> exact model_cubic h (by decide +kernel) (by decide +kernel)

/-- A saturated cubic copy can have no outgoing edge in the exterior. -/
theorem cubic_cut_into_patch {S G J : Finset (ℕ × ℕ)} {X : Finset ℕ}
    (c : ∀ v ∈ supp S, deg S v = 3) (sub : S ⊆ J) (sc : Subcubic J)
    (old : del G X ⊆ J) (outside : Disjoint X (supp S)) :
    cut G (supp S) ⊆ cut G X := by
  intro e he
  obtain ⟨hG, crosses⟩ := mem_cut.1 he
  apply mem_cut.2 ⟨hG, ?_⟩
  intro same
  have touch : e.1 ∈ supp S ∨ e.2 ∈ supp S := by tauto
  have away (v : ℕ) (hv : v ∈ supp S) : v ∉ X := fun hx => Finset.disjoint_left.1 outside hx hv
  have x₁ : e.1 ∉ X := touch.elim (fun mem => away _ mem) (fun mem hx => away _ mem (same.1 hx))
  have x₂ : e.2 ∉ X := fun hx => x₁ (same.2 hx)
  have stored := cubic_full_at c sub sc (old (mem_del.2 ⟨hG, x₁, x₂⟩)) touch
  exact crosses ⟨fun _ => snd_mem_supp stored, fun _ => fst_mem_supp stored⟩

/-- Count the boundary slots released by two distinct new arcs in a cubic
component. The statement also allows the patch and the component to cover
the whole graph. -/
theorem cubic_two_cut {S G : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f : ℕ × ℕ}
    (g : C4C G) (c : ∀ v ∈ supp S, deg S v = 3)
    (sub : S ⊆ insert e (insert f (del G X))) (sc : Subcubic (insert e (insert f (del G X))))
    (ext : supp S ⊆ supp G \ X) (ef : e ≠ f) (he : e ∈ S) (hf : f ∈ S)
    (newE : e ∉ del G X) (newF : f ∉ del G X) :
    (cut G (X ∪ supp S)).card + 4 = (cut G X).card := by
  have dis : Disjoint X (supp S) :=
    Finset.disjoint_left.2 fun _ hx hs => (Finset.mem_sdiff.1 (ext hs)).2 hx
  have old : del G X ⊆ insert e (insert f (del G X)) :=
    (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have all := cubic_cut_into_patch c sub sc old dis
  have inside_eq : inside G (supp S) = (S.erase e).erase f := by
    ext a
    constructor
    · intro ha
      obtain ⟨hG, u, v⟩ := mem_inside.1 ha
      have hB : a ∈ del G X := mem_del.2 ⟨hG, (Finset.mem_sdiff.1 (ext u)).2,
        (Finset.mem_sdiff.1 (ext v)).2⟩
      have hS := cubic_full_at c sub sc (old hB) (Or.inl u)
      exact Finset.mem_erase.2 ⟨fun k => newF (k ▸ hB), Finset.mem_erase.2 ⟨fun k => newE (k ▸ hB), hS⟩⟩
    · intro ha
      obtain ⟨af, h⟩ := Finset.mem_erase.1 ha
      obtain ⟨ae, hs⟩ := Finset.mem_erase.1 h
      have hG := del_subset ((Finset.mem_insert.1 ((Finset.mem_insert.1 (sub hs)).resolve_left ae)).resolve_left af)
      exact mem_inside.2 ⟨hG, fst_mem_supp hs, snd_mem_supp hs⟩
  have count := cubic_cut (fun v hv => g.cubic v (Finset.mem_sdiff.1 (ext hv)).1)
  rw [inside_eq] at count
  have first := Finset.card_erase_add_one he
  have second := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨ef.symm, hf⟩)
  have balance := card_cut_union_disjoint G dis
  rw [Finset.inter_eq_right.2 all] at balance
  have full := cubic_card c
  omega

end PairTable
end Seven
