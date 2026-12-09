module

public import Draft.Core.CapPinKeys
public import Draft.Core.LegReductionData
public import Draft.Core.PinEffectiveness

@[expose] public section

/-! # Effective physical pins carried by an end

The witnesses are the actual moves whose old arcs are in the end and
whose pin operations admit a map on the cluster. Distinct ends can
therefore add their own cardinality bounds.
-/

namespace Seven

open Finset

variable {G C E : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

theorem DoubleAligned.symm {x y : ℕ} (h : DoubleAligned C x y) : DoubleAligned C y x := by
  obtain ⟨u,v,ne,h1,h2⟩ := h
  have sym {z : ℕ} (a : Aligned C x y z) : Aligned C y x z := a.imp And.symm And.symm
  exact ⟨u,v,ne,sym h1,sym h2⟩

namespace MoveFamily

noncomputable def effectiveOn (F : MoveFamily G K X) (keep : LegMove → Bool) (C E : ArcPin.ArcSet) : Finset LegMove := by
  classical
  exact F.moves.filter fun m => m.old ∈ E ∧ (m.pin (keep m)).Effective C

theorem key_on {m : LegMove} (hm : m ∈ F.moves) (sub : E ⊆ F.graph) (legal : Oriented F.graph)
    {x y : ℕ} (edge : Nb E x y) (key : Endpoints m.old x y) : m.old ∈ E := by
  have arc : m.old ∈ F.graph := mem_union_right _ (mem_image_of_mem LegMove.old hm)
  rcases key with eq | eq <;> rcases edge with e | e
  · exact eq.symm ▸ e
  · exact False.elim (legal _ _ (eq ▸ arc) (sub e))
  · exact False.elim (legal _ _ (sub e) (eq ▸ arc))
  · exact eq.symm ▸ e

/-- The sufficient condition, for a single or run, which applies throughout a cap's spokes. -/
def PinTest (F : MoveFamily G K X) (keep : LegMove → Bool) (C E : ArcPin.ArcSet) : Prop :=
  ∀ m ∈ F.moves, m.old ∈ E → (m.first=m.last → ¬DoubleAligned C m.old.1 m.old.2) → (m.pin (keep m)).Effective C

end MoveFamily

namespace CapFrame

variable (T : CapFrame E) (o : Oriented G) (legal : Oriented F.graph)

theorem charges (keep : LegMove → Bool) (on : E ⊆ C) (shore : C ⊆ F.graph)
    (d : Subcubic C) (open' : T.Exposed C) (test : F.PinTest keep C E) :
    (T.keys o legal).card ≤ (F.effectiveOn keep C E).card := by
  classical
  have inGraph := on.trans shore
  have choose {i : Fin 6} (hi : i ∈ T.keys o legal) :
      ∃ m ∈ F.effectiveOn keep C E, Endpoints m.old (T.edge i).1 (T.edge i).2 := by
    obtain ⟨m,hm,hit,width⟩ := T.key_move o legal inGraph hi
    have edge := T.edge_present i (T.key_info o legal hi).1
    have mE := F.key_on hm inGraph legal edge hit
    have good : (m.pin (keep m)).Effective C := by
      apply test m hm mE
      intro ordinary
      have low : (T.cost o legal i).val≠2 := fun eq => width.1 eq ordinary
      have clear := T.key_clear o legal hi low on (legal.mono shore) d open'
      rcases hit with eq | eq
      · simpa only [eq] using clear
      · exact fun aligned => clear (by simpa only [eq] using aligned.symm)
    exact ⟨m,mem_filter.2 ⟨hm,mE,good⟩,hit⟩
  exact T.count_moves (fun _ hi => (T.key_info o legal hi).1) (fun _ hi => choose hi)

end CapFrame

namespace LegCut

variable {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)} {legs : TreeLegs G K u w mid br} {girth : Girth5 G}
local notation "I" => legs.runIndex girth

theorem pin_test {n : ℕ} {sel : (I).Selection} (T : MoveCatalog G K (sites sel) (arms sel))
    (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K) (hK : K ⊆ supp G)
    (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph) (same : InducedClusters.SameSupport T.family.graph)
    (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem) (pivot : BetaPivot)
    (i : InducedClusters.Index T.family.graph) (sC : E ⊆ InducedClusters.cluster i)
    (hit : ∀ S ⊆ InducedClusters.cluster i, Obstruction S → E ⊆ S) :
    T.family.PinTest (head sel) (InducedClusters.cluster i) E := by
  let R := reduction T ctx d clean hK oH dH same
  intro m hm edge test
  let p := m.pin (head sel m)
  have member : p ∈ R.elements := mem_image_of_mem _ hm
  have sub := InducedClusters.subset i
  have key : p.old ∈ R.cluster i := (m.pin_old _).symm ▸ sC edge
  have fresh : p.middle ∉ supp (R.cluster i) := fun h => R.fresh p member (supp_mono sub h)
  have within : supp (p.expand (R.cluster i)) ⊆ (supp G).erase R.reserve := by
    rw [p.support_expand key fresh]
    exact insert_subset (R.arm_sites _ member) ((supp_mono sub).trans R.old_sites)
  apply h.effective_of_no_doubleAligned theoremS pivot p (R.cluster i) key fresh
    (p.oriented_expand fresh (R.oriented.mono sub)) (p.subcubic_expand fresh (R.subcubic.mono sub))
    ((card_le_card within).trans_lt (card_erase_lt_of_mem R.reserve_mem))
    (fun S s bad => (m.pin_old _).symm ▸ hit S s bad edge)
  intro mixed dbl
  have ordinary : m.first=m.last := by
    by_contra ne
    cases flag : head sel m <;> simp [p,LegMove.pin,ne,flag] at mixed
  have unmodified : DoubleAligned (InducedClusters.cluster i) p.left p.right :=
    dbl.mono (erase_subset p.old (InducedClusters.cluster i))
  exact test ordinary (by simpa [p,LegMove.pin,ordinary,LegMove.old] using unmodified)

end LegCut
end Seven
