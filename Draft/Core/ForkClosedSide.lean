module

public import Draft.Core.DoubleLeafHistory
public import Draft.Core.ForkRunSets

@[expose] public section

/-! # Six possible branch colours from a leaf with no spanning contact -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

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

theorem left_end_mark (ok : (R).Admissible ps) {D b a : ℕ} (range : sel.range=.fork D b)
    (active : a ∈ C.openVariables) (edge : Nb G a (v 0)) (only : ∀ z ∈ C.openVariables, Nb G z (v 0) → z=a) :
    WithMark G V C.arms (v 0) (v 1) a := by
  have size := extent_pos sel
  have root := entry_pos sel ctx (i:=0) (Nat.zero_le _)
  exact single_end_mark T ctx d clean hK oH dH same C ok (Or.inl root) (by rw [range]; trivial)
    (entry_inside sel (Nat.zero_le _)) (entry_inside sel (by omega)) (endpoint_stars sel ctx).1 active edge only

include ctx in
theorem short_at_root {e : LegMove} {j : ℕ} (positive : 0 < j) (bound : j ≤ sel.extent)
    (F : RunView G C.conditions V C.openVariables (v 0) (v j) e) {z : ℕ} (mem : z ∈ e.arms) (touch : Nb G z (v 0)) :
    z=F.first := by
  rcases F.frame.owners _ (entry_inside sel (Nat.zero_le _)) _ mem touch with left | right
  · exact left.1
  · have eq := (full_index sel ctx).distinct _ (Nat.zero_le _) _ (bound.trans sel.extent_le) right.2
    omega

include ctx d clean in
theorem sorted_ends {D b : ℕ} (range : sel.range=.fork D b) {e m : LegMove} (eIn : e ∈ leftRuns (T:=T) C b)
    (mIn : m ∈ leftRuns (T:=T) C b) (ne : e≠m) : highSite sel e≠highSite sel m := by
  have room := fork_indices range
  have bound := (left_starts T ctx d clean C range eIn).2
  have size := separated_indices T ctx C (mem_filter.1 eIn).1
  have hit (p : LegMove) : pos sel p.firstSite=highSite sel p ∨ pos sel p.lastSite=highSite sel p :=
    (site_order sel p).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  exact fun eq => ne (one_incident_run T ctx (mem_filter.1 (mem_filter.1 eIn).1).1 (mem_filter.1 (mem_filter.1 mIn).1).1
    (i:=highSite sel e) (by omega) (by omega) (hit e) (eq.symm ▸ hit m))

theorem closed_fork_half [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {n D b : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (range : sel.range=.fork D b)
    (covered : ∀ z ∈ C.openVariables, Nb G z (v 0) → z ∈ earlyArms (leftRuns (T:=T) C b))
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (f : ℕ → Colour) (req : QMap C.conditions f) :
    ∃ B : Colours, 6≤B.card ∧ (C.word (zone sel) ctx.oriented xs last).PrefixDraw f
      (earlyArms (leftRuns (T:=T) C b)) (earlyLinks (leftRuns (T:=T) C b)) b B := by
  let E := leftRuns (T:=T) C b
  let W := C.word (zone sel) ctx.oriented xs last
  let Y := ColourChange.ofAut id aut_id
  have extent := fork_extent range
  obtain ⟨_,pos,hi,_⟩ := fork_indices range
  have regular {i : ℕ} (lo : 0 < i) (up : i < b) := before_fork T ctx d clean C failure S ends range lo up
  let barrier := final_fork_mark T ctx d clean hK oH dH same C ok failure S ends range
  by_cases empty : E=∅
  · have absent (z : ℕ) (hz : z ∈ C.openVariables) (near : Nb G z (v 0)) : False := by
      have h : z ∈ earlyArms E := covered z hz near
      simp only [earlyArms,empty,biUnion_empty,notMem_empty] at h
    have none (i : ℕ) : ∀ e ∈ E, i≠highSite sel e := by simp [empty]
    have leaf := closed_start T ctx d clean hK oH dH same C ok absent
    obtain ⟨B,width,read⟩ := six_before_cut T ctx d clean hK oH dH same C ok order Y f req pos (by omega) leaf
      (fun i lo up => regular lo up (none i)) (fun atLeast _ inside => barrier atLeast (none _) inside)
    apply OpenWord.local_six (Y:=Y) width
    intro x hx base outside
    refine ⟨base,fun _ _ => rfl,?_,read base outside hx⟩
    have noEdges : earlyLinks E=∅ := by simp [earlyLinks,empty]
    rw [noEdges]
    exact Y.of_changed_links (fun e he => (notMem_empty _ he).elim)
  have cap := left_capacity T ctx d clean C range (B:=∅) (by simp) (by simp)
  simp only [card_empty,Nat.add_zero] at cap
  change E.card ≤ 2 at cap
  have many := card_pos.2 (nonempty_iff_ne_empty.2 empty)
  by_cases one : E.card=1
  · obtain ⟨m,only⟩ := card_eq_one.1 one
    have mem : m ∈ E := only.symm ▸ mem_singleton_self _
    obtain ⟨zero,early⟩ := left_starts T ctx d clean C range mem
    have run := (mem_filter.1 mem).1
    have step := separated_indices T ctx C run
    let j := highSite sel m
    have room : 0 < j ∧ j<b := ⟨by dsimp only [j]; omega,early⟩
    obtain ⟨F⟩ := leaf_frame T ctx d clean C run zero
    have within : m.arms ⊆ C.openVariables :=
      fun _ hz => C.unconverted T (mem_filter.1 run).1 (mem_filter.1 run).2.1 (mem_filter.1 run).2.2 hz
    have contact : ∀ z ∈ C.openVariables, Nb G z (v 0) → z=F.first := by
      intro z active near
      have h : z ∈ earlyArms E := covered z active near
      have a : z ∈ m.arms := by simpa only [earlyArms,only,singleton_biUnion] using h
      exact short_at_root (T:=T) (ctx:=ctx) (C:=C) room.1 (by omega) F a near
    have leaf := left_end_mark T ctx d clean hK oH dH same C ok range (within F.members.1) F.frame.left.nb contact
    have outside (i : ℕ) (clear : i≠j) : ∀ e ∈ E, i≠highSite sel e := by
      intro e he
      have key : e=m := mem_singleton.1 (only ▸ he)
      subst e
      exact clear
    obtain ⟨U,six,draw⟩ := close_leaf_run T ctx d clean hK oH dH same C ok room.1 (by omega) run F leaf
      (fun i lo up => regular lo (by omega) (outside i (by omega))) order f req
    have normal := (OpenWord.covariant Y W f m.arms (chainLinks m) (j+1) U).2 draw
    obtain ⟨B,width,endRead⟩ := gap_six T ctx d clean hK oH dH same C ok order Y f req (i:=j+1) (j:=b)
      (by omega) (by omega) (by omega) within (by simpa only [card_map] using six) normal
      (fun i lo up => regular (by omega) up (outside i (by omega))) (fun sep _ node => barrier (by omega) (outside _ (by omega)) node)
    obtain ⟨B',six',answer⟩ := OpenWord.local_six width endRead
    exact ⟨B',six',by simpa only [earlyArms,earlyLinks,show leftRuns (T:=T) C b={m} from only,singleton_biUnion] using answer⟩
  have sorted {e t : LegMove} (different : e≠t) (both : E={e,t}) (earlier : highSite sel e<highSite sel t) :
      ∃ B : Colours, 6≤B.card ∧ W.PrefixDraw f (earlyArms E) (earlyLinks E) b B := by
    have eIn : e ∈ E := both.symm ▸ mem_insert_self ..
    have tIn : t ∈ E := both.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨e0,endE⟩ := left_starts T ctx d clean C range eIn
    obtain ⟨t0,endT⟩ := left_starts T ctx d clean C range tIn
    have es := (mem_filter.1 eIn).1
    have ts := (mem_filter.1 tIn).1
    have sep := separated_indices T ctx C es
    obtain ⟨F⟩ := leaf_frame T ctx d clean C es e0
    obtain ⟨J⟩ := leaf_frame T ctx d clean C ts t0
    have otherSites (i : ℕ) (eOff : i≠highSite sel e) (tOff : i≠highSite sel t) : ∀ x ∈ E, i≠highSite sel x := by
      intro x hx
      rcases (show x=e ∨ x=t by simpa only [both,mem_insert,mem_singleton] using hx) with rfl | rfl
      exacts [eOff,tOff]
    obtain ⟨B,width,read⟩ := double_leaf_history T ctx d clean hK oH dH same C ok (by omega) earlier endT (by omega)
      different es ts F J (fun i lo up miss miss' => regular lo up (otherSites i miss miss'))
      (fun sep _ whereAt => barrier (by omega) (otherSites _ (by omega) (by omega)) whereAt) order f req
    exact ⟨B,width,by simpa only [earlyArms,earlyLinks,both,biUnion_insert,singleton_biUnion] using read⟩
  obtain ⟨x,y,diff,form⟩ := card_eq_two.1 (by omega : E.card=2)
  have xIn : x ∈ E := form.symm ▸ mem_insert_self ..
  have yIn : y ∈ E := form.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  rcases lt_or_gt_of_ne (sorted_ends T ctx d clean C range xIn yIn diff) with lt | gt
  exacts [sorted diff form lt,sorted diff.symm (form.trans (pair_comm ..)) gt]

end Seven.LegCut
