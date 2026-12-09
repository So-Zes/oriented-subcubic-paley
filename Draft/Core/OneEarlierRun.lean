module

public import Draft.Core.TruncationHistory

@[expose] public section

/-! # A truncated path with one earlier short run and no shared arm -/

variable {scalarRows : Seven.OneOpen.State → ℕ} {fixedRows : Bool → Seven.OneOpen.Front → Prop}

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

theorem one_earlier_run [OneOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) {k l : ℕ} (range : sel.range=.truncation k l) (shared : C.sharedVariables=∅)
    {m e : LegMove} (run : m ∈ C.openRuns) (low : lowSite sel m=k) (high : highSite sel m=l)
    (early : C.openRuns.erase m={e}) (left : lowSite sel e=0) (right : highSite sel e<k)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  let j := highSite sel e
  let W := C.word (zone sel) ctx.oriented xs last
  have eIn : e ∈ C.openRuns.erase m := early.symm ▸ mem_singleton_self _
  have listed := (mem_erase.1 eIn).2
  have E := sel.truncation_extent range
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  have initial := separated_indices T ctx C listed
  rw [left] at initial
  have bounds : 0<j ∧ j<k := ⟨by dsimp [j]; omega,right⟩
  have byIndices := site_order sel e
  rw [left] at byIndices
  obtain ⟨a,b,q,r,s,F,qOut,rOut⟩ := indexed_run_ports T ctx d clean C listed byIndices
  let J : RunView G C.conditions V C.openVariables (v 0) (v j) e := ⟨a,b,q,r,s,F,qOut,rOut⟩
  have subset {z : ℕ} (h : z ∈ e.arms) : z ∈ C.openVariables := C.unconverted T
    (mem_filter.1 listed).1 (mem_filter.1 listed).2.1 (mem_filter.1 listed).2.2 h
  have partition := C.open_partition
  rw [shared,empty_union] at partition
  have classify {i z : ℕ} (small : i<k) (active : z ∈ C.openVariables) (nb : Nb G z (v i)) :
      (z=a ∧ i=0) ∨ (z=b ∧ i=j) := by
    obtain ⟨t,ht,arm⟩ := mem_biUnion.1 (partition ▸ active)
    have on : i ≤ sel.extent := by omega
    by_cases anchor : t=m
    · subst t
      have source := run_incidence T ctx d clean C on run arm nb
      omega
    · obtain rfl : t=e := mem_singleton.1 (early ▸ mem_erase.2 ⟨anchor,ht⟩)
      have eq {h : ℕ} (bd : h ≤ sel.extent) (same : v i=v h) : i=h :=
        (full_index sel ctx).distinct _ (on.trans sel.extent_le) _ (bd.trans sel.extent_le) same
      rcases F.owners _ (entry_inside sel on) _ arm nb with ⟨zA,name⟩ | ⟨zB,name⟩
      · exact Or.inl ⟨zA,eq (Nat.zero_le _) name⟩
      · exact Or.inr ⟨zB,eq (by omega) name⟩
  have room : sel.range.BeforeRun (pos sel (v 0)) := by
    rw [entry_pos sel ctx (Nat.zero_le _),range]
    change 0 < k
    omega
  have front := entry_inside sel (i:=0) (Nat.zero_le _)
  have leaf := single_end_mark T ctx d clean hK oH dH same C ok
    (Or.inl (entry_pos sel ctx (i:=0) (Nat.zero_le _))) room front (entry_inside sel (i:=1) (by omega))
    (endpoint_stars sel ctx).1 (subset J.members.1) F.left.nb
    (fun z hz nb => ((classify (i:=0) (by omega) hz nb).resolve_right (fun h => by omega)).1)
  have regular (i : ℕ) (lo : 0 < i) (hi : i<k) (skip : i≠j) : OrdinaryAt (T:=T) C i := by
    refine ⟨by rw [range]; exact hi,?_⟩
    rintro z ⟨_,_,_,_,star,_,_⟩ live
    exact (classify hi live star.nb₃.symm).elim (fun h => lo.ne' h.2) (fun h => skip h.2)
  have barrier (h : j+1<k) (z : ℕ) (node : Interior G V (v (k-1)) z) : z ∈ C.arms := by
    obtain ⟨good,bad,noBranch⟩ := truncation_barrier (sel:=sel) ctx range
    exact marked_at_barrier T ctx d clean hK oH dH same C ok (by omega) good bad noBranch node
      ((regular _ (by omega) (by omega) (by omega)).2 _ node)
  apply front_of_history T ctx d clean hK oH dH same C ok failure S ends range shared run low high
    (fun t ht => (mem_singleton.1 (early ▸ ht)).symm ▸ And.intro left right) order
  intro f req
  obtain ⟨U,width,draw⟩ := close_leaf_run T ctx d clean hK oH dH same C ok bounds.1 (by omega) listed J leaf
    (fun i lo hi => regular i lo (by omega) (by omega)) order f req
  let Y := ColourChange.ofAut id aut_id
  have normalized := (OpenWord.covariant Y W f e.arms (chainLinks e) (j+1) U).2 draw
  obtain ⟨B,six,finish⟩ := gap_six T ctx d clean hK oH dH same C ok order Y f req (i:=j+1) (j:=k)
    (by omega) (by omega) (by omega) (fun _ h => subset h) (by simpa only [card_map] using width) normalized
    (fun i lo hi => regular i (by omega) hi (by omega)) barrier
  obtain ⟨V',size,pathDraw⟩ := OpenWord.local_six six finish
  refine ⟨V',size,?_⟩
  simpa only [earlyArms,earlyLinks,early,singleton_biUnion] using pathDraw

end Seven.LegCut
