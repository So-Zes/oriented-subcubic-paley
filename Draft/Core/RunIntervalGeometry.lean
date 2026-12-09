module

public import Draft.Core.OpenRunPlacement
public import Draft.Core.RunSitePositions

@[expose] public section

/-! # The unique interior start of a truncated run -/

namespace Seven.LegCut

open Finset InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "I" => legs.runIndex girth
local notation "v" => atIndex sel

theorem truncation_runs (ok : (reduction T ctx d clean hK oH dH same).Admissible ps) {k l : ℕ}
    (range : sel.range=.truncation k l) : ∃ m ∈ C.openRuns, lowSite sel m=k ∧ highSite sel m=l ∧ k+2≤l ∧
      ∀ n ∈ C.openRuns, n=m ∨ (lowSite sel n=0 ∧ highSite sel n<k) := by
  obtain ⟨m,hm,low,high⟩ := distinguished_open T ctx d clean hK oH dH same C ok range
  have mLo : lowSite sel m=k := low
  have mHi : highSite sel m=l := high
  have gap := separated_indices T ctx C hm
  rw [mLo,mHi] at gap
  refine ⟨m,hm,mLo,mHi,gap,?_⟩
  intro n hn
  have hn' := (mem_filter.1 hn).1
  have choice := run_shape T ctx d clean hn' (mem_filter.1 hn).2.1
  rw [range] at choice
  rcases choice with complete | early
  · left
    have occurs (z : LegMove) (pos : lowSite sel z=k) : (LegCut.pos sel z.firstSite=k ∨ LegCut.pos sel z.lastSite=k) :=
      (site_order sel z).elim (fun h => Or.inl (h.1.trans pos)) (fun h => Or.inr (h.2.trans pos))
    obtain ⟨positive,proper,bound,_⟩ := sel.anchor_start range
    exact one_incident_run T ctx hn' (mem_filter.1 hm).1 positive (proper.trans_le bound) (occurs n complete.1) (occurs m mLo)
  · exact Or.inr early

end Seven.LegCut
