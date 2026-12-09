module

public import Draft.Core.GateNamedPlacement
public import Draft.Core.PackedGates

@[expose] public section

/-!
# Finite rows for elementary gates with coincident exterior names

It suffices to store a request strategy when an exceptional index has the
right directions and respects all named identifications. In every other
case the actual gate has an unconditional extension.
-/

namespace Seven.GateTable

open Finset

namespace Physical

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)
    (o : Oriented G) (clean : NoGoodRun G K) (d : Subcubic G) (legal : Oriented F.graph)
    (girth : Girth5 G) (cubic : ∀ v ∈ supp G, deg G v=3)
    (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)

local notation "C" => InducedClusters.cluster i
local notation "N" => P.names φ (contacts F o clean i φ)

include H d legal girth cubic sites in
/-- Read a signed row, including direction-dependent matchings, on the
physical cluster in the original graph. -/
theorem read_named_bank (space : 4 ≤ (F.gateCut o clean C).card) (bank : P.NamedBank) : F.GateRow o clean C := by
  let name : Slot P.kinds → ℕ := named N
  let cls := Representatives.rep name
  let signs := signsOf N P.ports.length
  have known : ∀ j < P.kinds.length, P.kinds[j]?≠some .run → signs.val.testBit j=(N).toward j := by
    intro j hj _
    exact signsOf_bit N (by simpa [Stencil.kinds] using hj)
  obtain ⟨bad,bans,cover,close,rows⟩ := bank
  by_cases live : ∃ w ∈ bad, signatureFits P.kinds signs w=true ∧ Compatible cls w
  · apply H.read_named o clean d legal girth cubic sites space cover known
    apply rows signs cls (Representatives.first_lt name) (Representatives.fixed name) _ live
    intro e he eq
    exact H.distinct_names o clean girth d legal cubic sites (Port.in_range (P := P) e.1.proper) (Port.in_range (P := P) e.2.proper)
      (close _ he) ((Representatives.same name _ _).1 eq)
  · apply MoveFamily.GateRow.full F o clean C (card_pos.1 (by omega))
    apply cover.physical N (H.match_rules o clean d legal girth sites)
    intro f _ _ member
    exact live ⟨_,member,fits_signature ((N).normal f) known,compatible_normal N f⟩

end Physical
end Seven.GateTable

namespace Seven.GateCore

open Finset GateTable

/-- The finite elementary portion of Section 14, independent of path or
cluster geometry and of the natural names of the host vertices. -/
def ElementaryTable : Prop :=
  ∀ (j : Tag) (w : Fin (3^(arcs j).length)), RowBudget j (packedMode j w) →
    Girth5 (skeleton (arcs j).toFinset (packedMode j w)) →
    NoSharedPentagon (skeleton (arcs j).toFinset (packedMode j w)) → (packedStencil j w).NamedBank

set_option maxRecDepth 10000 in
theorem four_sites : ∀ j : Tag, 4 ≤ (supp (numbers j).toFinset).card := by decide +kernel

theorem packed_room {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X} {i : InducedClusters.Index F.graph}
    {j : Tag} {w : ℕ} {φ : ℕ → ℕ} (H : Physical F (packedStencil j w) φ i) (o : Oriented G)
    (clean : NoGoodRun G K) : 4 ≤ (F.gateCut o clean (InducedClusters.cluster i)).card := by
  have lower := four_sites j
  have card : (supp (InducedClusters.cluster i)).card=(supp (numbers j).toFinset).card := by
    rw [H.copy,supp_ren,card_image_of_injOn H.injective]
    rfl
  exact (lower.trans_eq card.symm).trans (card_le_card subset_union_left)

end Seven.GateCore

namespace Seven.LegCut

open Finset GateCore InducedClusters GateTable

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
    (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (legal : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)

theorem elementary_banks (noMap : Stmt.ObstructionNoMap) (sep : NoSharedPentagon G)
    (rows : GateCore.ElementaryTable) :
    ElementaryGates T ctx d clean hK legal dH same := by
  apply elementary_packed T ctx d clean hK legal dH same noMap sep
  intro j word i φ H money short separate
  apply H.read_named_bank ctx.oriented clean d legal girth ctx.cubic _ (packed_room H ctx.oriented clean)
    (rows j word money short separate)
  intro m hm
  exact ⟨mem_union_left _ (T.names _ hm).2.1,mem_union_left _ (T.names _ hm).2.2⟩

end Seven.LegCut
