module

public import Draft.Core.OrdinaryWordSegment
public import Draft.Core.TruncatedFixedSites

@[expose] public section

/-! # Locating every open letter along the selected path -/

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same

def OrdinaryAt (C : T.family.Choices ps) (i : ℕ) : Prop := sel.range.BeforeRun i ∧
  ∀ a, Interior G V (v i) a → a ∉ C.openVariables

include ctx d clean in
theorem interior_open_run {n : ℕ} (fail : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {i a : ℕ} (lo : 0 < i) (hi : i < sel.extent) (open' : a ∈ C.openVariables) (near : Nb G a (v i)) :
    ∃ m ∈ C.openRuns, a ∈ m.arms ∧ (i=lowSite sel m ∨ i=highSite sel m) := by
  have on := entry_inside sel hi.le
  have atI := entry_pos sel ctx hi.le
  rcases C.open_shape T (zone sel) open' with ⟨m,hm,none,pair,member⟩ | ⟨x,hx,y,hy,apart,ax,ay⟩
  · obtain ⟨run,_,_⟩ := (T.family.valid _ hm).shape.resolve_left (fun h => pair h.1)
    have unique := run.only_sites clean ctx.oriented d ctx.tree
    have eq : a=m.first ∨ a=m.last := by simpa only [LegMove.arms,mem_insert,mem_singleton] using member
    have own : i=pos sel m.firstSite ∨ i=pos sel m.lastSite := by
      rcases eq with rfl | rfl
      · exact Or.inl (atI.symm.trans (congrArg (pos sel) (unique.1 _ ((zone sel).sites on) near)))
      · exact Or.inr (atI.symm.trans (congrArg (pos sel) (unique.2 _ ((zone sel).sites on) near)))
    refine ⟨m,mem_filter.2 ⟨hm,pair,none⟩,member,?_⟩
    rcases site_order sel m with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases own with h | h
    exacts [Or.inl (h.trans a),Or.inr (h.trans b),Or.inr (h.trans a),Or.inl (h.trans b)]
  · have index := full_index sel ctx
    have pure := index.internal i (hi.trans_le sel.extent_le) lo
    have u {z : ℕ} (hz : z ∈ K) (az : Nb G a z) : z=v i :=
      fail.arm_at_pure S ends girth ctx.tree.source ((zone sel).sites on)
        ((zone sel).outside _ (mem_sdiff.1 open').1) pure near.symm hz az
    exact False.elim (apart ((u ((zone sel).sites hx) ax).trans (u ((zone sel).sites hy) ay).symm))

include ctx d clean in
theorem regular_between {n : ℕ} (fail : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {i : ℕ} (lo : 0 < i) (hi : i < sel.extent)
    (skipEnds : ∀ m ∈ C.openRuns, i≠lowSite sel m ∧ i≠highSite sel m)
    {a : ℕ} (here : Interior G V (v i) a) : a ∉ C.openVariables := by
  rintro used
  obtain ⟨_,_,p,q,star,_,_⟩ := here
  obtain ⟨m,hm,_,whereAt⟩ := interior_open_run T ctx d clean C fail S ends lo hi used star.nb₃.symm
  exact whereAt.elim (skipEnds m hm).1 (skipEnds m hm).2

theorem marked_at_barrier (ok : (R).Admissible ps) {i a : ℕ} (hi : i ≤ sel.extent)
    (room : sel.range.BeforeRun i) (forbidden : ¬sel.range.Allows i)
    (notBranch : ∀ b q, br=some (b,q) → b≠v i) (here : Interior G V (v i) a) (closed : a ∉ C.openVariables) :
    a ∈ C.arms := by
  by_contra free
  obtain ⟨on,off,p,q,star,_,_⟩ := here
  have posI := entry_pos sel ctx hi
  rcases unmarked_in_segment T ctx C on star.nb₃ off free closed (posI.symm ▸ room) with ⟨p,hp,rfl⟩ | branch
  · exact forbidden (posI ▸ pinned_range T ctx d clean hK oH dH same ok hp on star.nb₃.symm)
  · exact notBranch _ _ branch rfl

include ctx in
theorem fork_barrier {D b i : ℕ} (range : sel.range=.fork D b) (hi : i ≤ sel.extent) (near : Nat.dist i b=1) :
    ¬sel.range.Allows i ∧ ∀ z q, br=some (z,q) → z≠v i := by
  have entire : sel.Entire := by intro k l h; rw [range] at h; contradiction
  refine ⟨fun permitted => ?_,?_⟩
  · rw [range] at permitted
    exact (show ¬2≤Nat.dist i b by omega) permitted.2.2
  · rintro z q branch rfl
    have eq := branch_index entire branch
    rw [range,entry_pos sel ctx hi] at eq
    have order := (PinRange.fork.inj eq).2
    rw [order,Nat.dist_self] at near
    contradiction

include ctx in
theorem truncation_barrier {k l : ℕ} (range : sel.range=.truncation k l) :
    sel.range.BeforeRun (k-1) ∧ ¬sel.range.Allows (k-1) ∧ ∀ z q, br=some (z,q) → z≠v (k-1) := by
  have spec := sel.anchor_start range
  have total := sel.truncation_extent range
  have room : sel.range.BeforeRun (k-1) := by rw [range]; change k-1<k; omega
  refine ⟨room,?_,?_⟩
  · rw [range]
    change ¬(0<k-1 ∧ k-1+2≤k)
    omega
  · rintro z q branch rfl
    have posI := entry_pos sel ctx (i:=k-1) (by omega)
    have no := branch_in_segment (posI.symm ▸ room) branch
    rw [range] at no
    contradiction

end Seven.LegCut
