module

public import Draft.Core.TruncatedContacts
public import Draft.Core.IndexedGap

@[expose] public section

/-! # Closing the surviving run after its earlier companion -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable {T : MoveCatalog G K (sites sel) (arms sel)} (ctx : TreeContext G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "bond" => RouteIndex.bond G v

private theorem run_zero_arm : ∀ i : OneOpen.Slot, paley 0 (OneOpen.arm i) := by decide +kernel

theorem close_retained_run [OneOpen.Tables scalarRows] {j : ℕ} (positive : 0 < j) (hi : j < sel.extent) {m : LegMove}
    (run : m ∈ C.openRuns) (F : RunView G C.conditions V C.openVariables (v 0) (v j) m)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange)
    (f : ℕ → Colour) (req : QMap C.conditions f) (zero : Y.labels (f F.left)=0) (forward : Y.sign F.sense=true)
    {A : Finset ℕ} (sub : A ⊆ C.openVariables) (apart : Disjoint m.arms A) {L : ArcPin.ArcSet}
    {U : OneOpen.Front} {p : Bool} (live : OneOpen.Covered (Y.sign (bond (j-1))) p U)
    (read : (Y.word (C.word (zone sel) ctx.oriented xs last)).IndexedDraw (Y.labels ∘ f) A (Y.graph L) j F.first U) :
    ∃ B : Colours, 6≤B.card ∧ (Y.word (C.word (zone sel) ctx.oriented xs last)).PrefixDraw (Y.labels ∘ f)
      (A∪m.arms) (Y.graph (L∪chainLinks m)) (j+1) B := by
  let W := C.word (zone sel) ctx.oriented xs last
  have within {z : ℕ} (hz : z ∈ m.arms) : z ∈ C.openVariables :=
    C.unconverted T (mem_filter.1 run).1 (mem_filter.1 run).2.1 (mem_filter.1 run).2.2 hz
  have second := within F.members.2
  have chart := word_chart ctx C order Y
  have rq : paley (Y.labels (f F.right)) 0 := by
    have h : incident (Y.sign F.sense) (Y.labels (f F.right)) (Y.labels (f F.left)) :=
      (Y.law ..).2 (req.sarc F.frame.shore)
    rwa [forward,zero,incident_true] at h
  let M := OneOpen.closeFront U (OneOpen.closing (Y.labels (f F.right)))
  have size : 3≤M.card := OneOpen.run_size live rq
  have signEnd : Y.sign (dir G F.last (v j))=false := by rw [←F.frame.right.eq_dir ctx.oriented,Y.sign_not,forward,Bool.not_true]
  have outgoing : Y.sign (bond j)=true := by
    have h := congrArg Y.sign (internal_signs sel ctx positive hi F.frame.right.nb).1
    rw [signEnd,Y.sign_not] at h
    exact (Bool.not_inj (x:=true) h).symm
  have ext := interior_with_open (T:=T) (ctx:=ctx) (C:=C) positive hi second F.frame.right.nb
  have free : F.last ∉ C.arms := fun h => (mem_sdiff.1 second).2 (mem_union_left _ h)
  refine ⟨spread true M,spread_six _ size,?_⟩
  intro y hy base outer
  obtain ⟨x,hx,xy⟩ := mem_spread.1 hy
  obtain ⟨i,_,both⟩ := mem_biUnion.1 hx
  obtain ⟨before,closing⟩ := mem_inter.1 both
  obtain ⟨b,ab,br',xb⟩ := OneOpen.bit_closing.1 (CleanWindow.mem_view.1 closing)
  let seed (z : ℕ) := if z=F.first then OneOpen.arm i else if z=F.last then b else base z
  have seedA : seed F.first=OneOpen.arm i := by simp [seed]
  have seedB : seed F.last=b := by simp [seed,F.frame.apart.symm]
  have preserve (z : ℕ) (hz : z ∉ m.arms) : seed z=base z := by
    have no {w : ℕ} (h : w ∈ m.arms) : z≠w := fun eq => hz (eq.symm ▸ h)
    simp only [seed,ite_eq_right (no F.members.1),ite_eq_right (no F.members.2)]
  have outside (z : ℕ) (hz : z ∉ C.openVariables) : seed z=Y.labels (f z) :=
    (preserve z (fun h => hz (within h))).trans (outer z hz)
  obtain ⟨g,keep,old,atX⟩ := read i x before seed outside seedA
  have untouched (z : ℕ) (hz : z ∉ A∪m.arms) : g z=base z :=
    (keep z (fun h => hz (mem_union_left _ h))).trans (preserve z (fun h => hz (mem_union_right _ h)))
  have safe {z : ℕ} (h : z ∈ m.arms) : z ∉ A := fun bad => disjoint_left.1 apart h bad
  have gA := (keep F.first (safe F.members.1)).trans seedA
  have gB := (keep F.last (safe F.members.2)).trans seedB
  have agree (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) :=
    (keep z (fun h => hz (sub h))).trans (outside z hz)
  have qa : incident (Y.sign F.sense) (g F.left) (g F.first) := by
    rw [forward,agree _ F.leftOut,zero,gA]
    exact incident_true.2 (run_zero_arm i)
  have middle : incident (Y.sign F.sense) (g F.first) (g F.last) := by rw [forward,gA,gB]; exact incident_true.2 ab
  have lastArc : incident (Y.sign F.sense) (g F.last) (g F.right) := by rw [forward,gB,agree _ F.rightOut]; exact incident_true.2 br'
  let raw := Y.labels.symm ∘ g
  have recovers : Y.labels ∘ raw=g := by funext z; exact Y.labels.apply_symm_apply _
  have earlier : QMap L raw := (Y.qmap _ _).1 (recovers.symm ▸ old)
  have restored := F.frame.links raw (Y.read_incident qa) (Y.read_incident middle) (Y.read_incident lastArc)
  have bothMaps : QMap (L∪chainLinks m) raw := fun e he => (mem_union.1 he).elim (earlier e) (restored e)
  refine ⟨g,untouched,Y.of_changed_links bothMaps,?_⟩
  rw [←segment_join (Y.word W).path (Nat.zero_le j) (Nat.le_succ j),OpenWord.front_append,
    chart.head (Nat.lt_succ_self j) (by omega),show segment (Y.word W).path (j+1) (j+1)=[] by simp [PathWord.segment]]
  change y ∈ spread (Y.sign (bond j))
    (OpenWord.front ((Y.word W).palette g) (segment (Y.word W).path 0 j) univ ∩ (Y.word W).palette g (v j))
  rw [outgoing,C.changed_inner (zone sel) ctx.oriented Y f g agree ext]
  simp only [MoveFamily.Choices.changedContact,ite_eq_right free,signEnd,gB]
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨atX,mem_row.2 (incident_false.2 xb)⟩,xy⟩

end Seven.LegCut
