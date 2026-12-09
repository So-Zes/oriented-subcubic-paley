module

public import Draft.Core.TruncatedPhysical
public import Draft.Core.LeafRunGroups
public import Draft.Core.RecolouredGap
public import Draft.Core.WordLinkCover

@[expose] public section

/-! # Feeding all the completed early runs into the fixed truncation suffix -/

variable {fixedRows : Bool → Seven.OneOpen.Front → Prop}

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

private theorem allowed : ∀ j : OneOpen.Slot, paley 0 (OneOpen.arm j) := by decide +kernel

theorem front_of_history [OneOpen.Truncated.EndRows fixedRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) {k l : ℕ} (range : sel.range=.truncation k l) (shared : C.sharedVariables=∅)
    {m : LegMove} (run : m ∈ C.openRuns) (low : lowSite sel m=k) (high : highSite sel m=l)
    (others : ∀ e ∈ C.openRuns.erase m, lowSite sel e=0 ∧ highSite sel e<k)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (ready : ∀ f, QMap C.conditions f → ∃ U : Colours, 6≤U.card ∧
      (C.word (zone sel) ctx.oriented xs last).PrefixDraw f (earlyArms (C.openRuns.erase m))
        (earlyLinks (C.openRuns.erase m)) k U) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  let W := C.word (zone sel) ctx.oriented xs last
  let early := C.openRuns.erase m
  let A := earlyArms early
  let L := earlyLinks early
  have sub : A ⊆ C.openVariables := early_in T C (erase_subset ..)
  have separate : Disjoint m.arms A := early_clear T C run
  have total := sel.truncation_extent range
  have positive := (sel.anchor_start range).1
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  have portOrder := site_order sel m
  rw [low,high] at portOrder
  obtain ⟨a,b,q,r,s,F,qOff,rOff⟩ := indexed_run_ports T ctx d clean C run portOrder
  have inside {z : ℕ} (h : z ∈ m.arms) : z ∈ C.openVariables :=
    C.unconverted T (mem_filter.1 run).1 (mem_filter.1 run).2.1 (mem_filter.1 run).2.2 h
  have am : a ∈ m.arms := F.opened.symm ▸ mem_insert_self ..
  have bm : b ∈ m.arms := F.opened.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have atEnd (p : ℕ) (apart : p≠b) (near : Nb G p (v l)) (h : p ∈ C.openVariables) : False := by
    have partition := C.open_partition
    rw [shared,empty_union] at partition
    obtain ⟨n,hn,member⟩ := mem_biUnion.1 (partition ▸ h)
    by_cases eq : n=m
    · subst n
      rcases F.owners _ (entry_inside sel total.ge) _ member near with ⟨_,wrong⟩ | ⟨yes,_⟩
      · have bound := sel.extent_le
        have h := (full_index sel ctx).distinct l (by omega) k (by omega) wrong
        omega
      · exact apart yes
    · obtain ⟨lo,hi⟩ := others n (mem_erase.2 ⟨eq,hn⟩)
      have seen := run_incidence T ctx d clean C total.ge hn member near
      omega
  apply truncated_finish T ctx d clean hK oH dH same C ok failure S ends range gap (inside am) (inside bm)
    F.left F.right F.shore atEnd order
  intro f req Y zero straight
  obtain ⟨U,size,draw⟩ := ready f req
  let B := U.map Y.labels.toEmbedding
  have generated := (OpenWord.covariant Y W f A L k U).2 draw
  refine ⟨B,by simpa only [B,card_map] using size,?_⟩
  intro i z x az zr atX
  let seed (w : ℕ) := if w=a then OneOpen.arm i else if w=b then z else Y.labels (f w)
  have seedA : seed a=OneOpen.arm i := by simp [seed]
  have seedB : seed b=z := by simp [seed,F.apart.symm]
  have preserve (w : ℕ) (hw : w ∉ C.openVariables) : seed w=Y.labels (f w) := by
    have no {other : ℕ} (h : other ∈ m.arms) : w≠other := fun eq => hw (eq.symm ▸ inside h)
    simp only [seed,ite_eq_right (no am),ite_eq_right (no bm)]
  obtain ⟨g,keep,old,reach⟩ := generated x atX seed preserve
  have agree (w : ℕ) (hw : w ∉ C.openVariables) : g w=Y.labels (f w) := (keep w (fun h => hw (sub h))).trans (preserve w hw)
  have safe {w : ℕ} (h : w ∈ m.arms) : w ∉ A := fun bad => disjoint_left.1 separate h bad
  have gA := (keep a (safe am)).trans seedA
  have gB := (keep b (safe bm)).trans seedB
  have qa : incident (Y.sign s) (g q) (g a) := by rw [straight,agree q qOff,zero,gA]; exact incident_true.2 (allowed i)
  have ab : incident (Y.sign s) (g a) (g b) := by rw [straight,gA,gB]; exact incident_true.2 az
  have br : incident (Y.sign s) (g b) (g r) := by rw [straight,gB,agree r rOff]; exact incident_true.2 zr
  let original := Y.labels.symm ∘ g
  have back : Y.labels ∘ original=g := by funext w; exact Y.labels.apply_symm_apply _
  have fixed : QMap L original := (Y.qmap L original).1 (back.symm ▸ old)
  have current := F.links original (Y.read_incident qa) (Y.read_incident ab) (Y.read_incident br)
  have maps := C.mixed_links (xs:=xs) (last:=last) (zone sel) ctx.oriented original (fun n hn => by
    by_cases eq : n=m
    · exact eq.symm ▸ current
    · exact fun e he => fixed e (mem_biUnion.2 ⟨n,mem_erase.2 ⟨eq,hn⟩,he⟩))
    (fun _ used => False.elim (notMem_empty _ (shared ▸ used)))
  exact ⟨g,agree,gA,gB,Y.of_changed_links maps,reach⟩

end Seven.LegCut
