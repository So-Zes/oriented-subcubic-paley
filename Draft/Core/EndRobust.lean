module

public import Draft.Core.EndCapMarks
public import Draft.Core.ArcRequest
public import Draft.Parts.Arcs.Short

@[expose] public section

/-!
# A short cycle survives one arc deletion

The nine end-piece templates and all short closures have this property.
On a long chain one can also delete two arcs because the end pieces are
disjoint. The checks cover 436 erasures, including the empty erasure.
-/

namespace Seven
namespace ChainEnds
open PairTable

private theorem robust_copy {l : List Edge} {S : Finset (ℕ × ℕ)} (checked : robustB l = true)
    (copy : Copy l S) : Robust S := by
  obtain ⟨g,ig,rfl⟩ := copy
  rw [arcsOf_eq_ren]
  exact (robust_of_robustB checked).ren ig

theorem EndPiece.robust {A : Finset (ℕ × ℕ)} {x y : ℕ} (h : EndPiece A x y) : Robust A := by
  obtain ⟨l,model,copy⟩ := Cap.model_of_end h
  apply robust_copy _ copy
  cases model with
  | diamond => decide +kernel
  | square s r k => exact (by decide +kernel : ∀ a b c, robustB (Cap.quad a b c) = true) s r k

theorem TwoPieces.short_after_two {S : Finset (ℕ × ℕ)} (h : TwoPieces S) (e f : ℕ × ℕ) :
    HasShort ((S.erase e).erase f) := by
  obtain ⟨A, i, B, j, dis, ⟨_, _, a⟩, _, _, b⟩ := h
  exact a.robust.erase₂ b.robust (Finset.disjoint_left.2 fun _ he hf =>
    Finset.disjoint_left.1 dis (fst_mem_supp he) (fst_mem_supp hf)) i j e f

theorem obstruction_robust_nat {S : Finset (ℕ × ℕ)} (bad : Obstruction S) : Robust S := by
  rcases obstruction_models bad with ⟨A,sub,_,_,_,⟨_,_,endp⟩,_⟩ | ⟨l,shape,copy⟩
  · exact endp.robust.mono sub
  · apply robust_copy _ copy
    have d : ∀ r k, robustB (diamond r k) = true := by decide +kernel
    have q : ∀ s r k t b, robustB (four s r k t b) = true := by decide +kernel
    have spor : ∀ l ∈ sporadic, robustB l = true ∧ robustB (l.map Prod.swap) = true := by decide +kernel
    cases shape with
    | gamma r k => exact d r k
    | square s r k t b => exact q s r k t b
    | spor _ hl => exact (spor _ hl).1
    | reversed l hl => exact (spor l hl).2

end ChainEnds

theorem short_after_erase : ShortAfterErase := fun _ obs e girth =>
  girth.not_short ((ChainEnds.obstruction_robust_nat obs).erase_self e)

end Seven
