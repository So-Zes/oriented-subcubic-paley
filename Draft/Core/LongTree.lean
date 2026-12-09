module

public import Draft.Core.LegReduction
public import Draft.Core.ClusterFibres
public import Draft.Core.MoveWords
public import Draft.Core.GateCases
public import Draft.Core.GoodRun
public import Draft.Core.PinEffectiveness

@[expose] public section

/-! # Applying separated physical pins to a nonsingleton tree

The word uses the prefix or reversed suffix actually removed by the cut.
Each pinned old arc belongs to an induced obstruction cluster, which
selects a unique physical move even if other shore arcs occur in parallel.
-/

namespace Seven.LegCut

open Finset InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

variable {sel : (legs.runIndex girth).Selection} (C : MoveCatalog G K (sites sel) (arms sel))
  (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K) (hK : K ⊆ supp G)
  (oH : Oriented C.family.graph) (dH : Subcubic C.family.graph) (same : SameSupport C.family.graph)

local notation "R" => reduction C ctx d clean hK oH dH same

noncomputable def modes {ps : List ArcPin} (legal : (R).Admissible ps) : C.family.Choices ps := by
  apply C.family.choices legal.independent
  · intro p hp
    obtain ⟨m,hm,eq⟩ := (slots C ctx).source (mem_sdiff.1 (legal.usable p hp)).1
    exact ⟨m,hm,head sel m,eq⟩
  · intro p hp m hm t ht key key'
    obtain ⟨i,inC,_⟩ := legal.clustered p hp
    exact C.family.unique_cluster_move hm ht (key.trans key'.symm) ctx.oriented d oH (key.symm ▸ inC)

/-- The finite frontier statement uses the original boundary names of the selected moves. -/
def WordRows : Prop :=
  ∀ (ps : List ArcPin) (ok : (R).Admissible ps), ∃ xs last, TreeRoute G K (xs ++ [last]) ∧
    (xs ++ [last]).toFinset=sites sel ∧
      ((modes C ctx d clean hK oH dH same ok).word (zone sel) ctx.oriented xs last).FrontCertificate

theorem word_extension (table : WordRows C ctx d clean hK oH dH same) : (R).WordExtension := by
  intro ps ok f hf
  obtain ⟨xs,last,path,sites',certificate⟩ := table ps ok
  exact (modes C ctx d clean hK oH dH same ok).extends (zone sel) ctx.oriented girth path sites' certificate hf

/-- Apply both finite families to this actual reduction. -/
theorem impossible {n : ℕ} (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (close : RecloseBeta)
    (tips : ObstructionTipSquare) (ends : ShortAfterErase)
    (word : WordRows C ctx d clean hK oH dH same) (gates : (R).GateCases) : False :=
  (R).contradicts_failure h theoremS noMap close ((R).gateBounds_of_cases h theoremS tips ends girth gates)
    (word_extension C ctx d clean hK oH dH same word)

end Seven.LegCut

namespace Seven

open Finset InducedClusters

/-- The two remaining finite inputs evaluated on the actual selected path.
The gate input provides the boundary requests on the physical cluster pieces. -/
def TreeTables : Prop :=
  ∀ {n : ℕ} {G : ArcPin.ArcSet} {K : Finset ℕ}, CoreFailure n G → Stmt.ObstructionTheorem →
    Stmt.ObstructionNoMap → ObstructionAttachment → BetaPivot → ShortAfterErase → ObstructionTipSquare →
    NoSharedPentagon G → PentagonBlocks G → 3≤K.card →
    ∀ {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    (L : TreeLegs G K u w mid br) (g : Girth5 G) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (sel : (L.runIndex g).Selection),
    let C := LegCut.catalog sel ctx d clean
    ∀ (oH : Oriented C.family.graph) (dH : Subcubic C.family.graph) (same : SameSupport C.family.graph),
      LegCut.WordRows C ctx d clean hK oH dH same ∧ (LegCut.reduction C ctx d clean hK oH dH same).GateCases

/-- The order-at-least-three tree alternative of §15. -/
theorem CoreFailure.no_long_tree {n : ℕ} {G : ArcPin.ArcSet} {K : Finset ℕ} (h : CoreFailure n G)
    (s : Stmt.ObstructionTheorem) (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment)
    (pivot : BetaPivot) (ends : ShortAfterErase) (tips : ObstructionTipSquare)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (tree : ClosedBlockingTree G K) (hK : K ⊆ supp G) (large : 3≤K.card) (tables : TreeTables) : False := by
  have ctx := h.tree_context s ends girth tree (by omega)
  have clean := h.no_good_run s ends girth sep pent tree
  obtain ⟨a,z,mid,br,L,sel,legal,deg,same,_⟩ :=
    LegCut.CoreFailure_reduction h s noMap attach ends tips girth sep pent ctx hK (by omega) clean
  let C := LegCut.catalog sel ctx h.subcubic clean
  obtain ⟨word,gates⟩ := tables h s noMap attach pivot ends tips sep pent large L girth ctx h.subcubic clean hK sel legal deg same
  exact LegCut.impossible C ctx h.subcubic clean hK legal deg same h s noMap pivot.reclose tips ends word gates

end Seven
