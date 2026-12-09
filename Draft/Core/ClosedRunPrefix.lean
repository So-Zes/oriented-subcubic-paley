module

public import Draft.Core.TruncatedContacts
public import Draft.Core.PhysicalOnePrefix
public import Draft.Core.PrefixRecolour
public import Draft.Core.PairOpenEnds

@[expose] public section

/-! # Closing the first short run leaves six physical boundary colours -/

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

private theorem aux : ∀ i : OneOpen.Slot, paley 0 (OneOpen.arm i) := by decide +kernel

theorem close_leaf_run [OneOpen.Tables scalarRows] (ok : (R).Admissible ps) {j : ℕ} (positive : 0<j) (hi : j<sel.extent) {m : LegMove}
    (open' : m ∈ C.openRuns) (F : RunView G C.conditions V C.openVariables (v 0) (v j) m)
    (leaf : WithMark G V C.arms (v 0) (v 1) F.first)
    (regular : ∀ i, 0 < i → i<j → sel.range.BeforeRun i ∧ ∀ a, Interior G V (v i) a → a ∉ C.openVariables)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (f : ℕ → Colour) (req : QMap C.conditions f) :
    let W := C.word (zone sel) ctx.oriented xs last
    ∃ B : Colours, 6≤B.card ∧ W.PrefixDraw f m.arms (chainLinks m) (j+1) B := by
  let W := C.word (zone sel) ctx.oriented xs last
  obtain ⟨Y,zero,forward⟩ := ColourChange.start_normalization (f F.left) F.sense
  have member := (mem_filter.1 open').1
  have within {a : ℕ} (h : a ∈ m.arms) : a ∈ C.openVariables :=
    C.unconverted T member (mem_filter.1 open').2.1 (mem_filter.1 open').2.2 h
  have first := within F.members.1
  have second := within F.members.2
  have start : Y.sign (dir G F.first (v 0))=true := by rw [←F.frame.left.eq_dir ctx.oriented,forward]
  obtain ⟨U,p,state,read⟩ := one_prefix T ctx d clean hK oH dH same C ok order Y f req positive hi.le
    first leaf start regular
  have chart := word_chart ctx C order Y
  have rq : paley (Y.labels (f F.right)) 0 := by
    have h : incident (Y.sign F.sense) (Y.labels (f F.right)) (Y.labels (f F.left)) :=
      (Y.law F.sense (f F.right) (f F.left)).2 (req.sarc F.frame.shore)
    simpa only [forward,zero,incident_true] using h
  let M := OneOpen.closeFront U (OneOpen.closing (Y.labels (f F.right)))
  have size : 3≤M.card := OneOpen.run_size state rq
  have signEnd : Y.sign (dir G F.last (v j))=false := by rw [←F.frame.right.eq_dir ctx.oriented,Y.sign_not,forward,Bool.not_true]
  have bond : Y.sign (RouteIndex.bond G v j)=true := by
    have h := congrArg Y.sign (internal_signs sel ctx positive hi F.frame.right.nb).1
    rw [signEnd,Y.sign_not] at h
    exact (Bool.not_inj (x:=true) h).symm
  have ext := interior_with_open (T:=T) (ctx:=ctx) (C:=C) positive hi second F.frame.right.nb
  have free : F.last ∉ C.arms := fun h => (mem_sdiff.1 second).2 (mem_union_left _ h)
  apply OpenWord.local_six (Y:=Y) (U:=spread true M) (spread_six _ size)
  intro y hy base outer
  obtain ⟨x,hx,xy⟩ := mem_spread.1 hy
  obtain ⟨i,_,both⟩ := mem_biUnion.1 hx
  obtain ⟨before,closing⟩ := mem_inter.1 both
  obtain ⟨b,ab,br',xb⟩ := OneOpen.bit_closing.1 (CleanWindow.mem_view.1 closing)
  let g (z : ℕ) := if z=F.first then OneOpen.arm i else if z=F.last then b else base z
  have gA : g F.first=OneOpen.arm i := by simp [g]
  have gB : g F.last=b := by simp [g,F.frame.apart.symm]
  have keep (z : ℕ) (hz : z ∉ m.arms) : g z=base z := by
    have no {w : ℕ} (h : w ∈ m.arms) : z≠w := fun eq => hz (eq.symm ▸ h)
    simp only [g,ite_eq_right (no F.members.1),ite_eq_right (no F.members.2)]
  have agree (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) :=
    (keep z (fun h => hz (within h))).trans (outer z hz)
  have qa : incident (Y.sign F.sense) (g F.left) (g F.first) := by
    rw [forward,agree _ F.leftOut,zero,gA]
    exact incident_true.2 (aux i)
  have middle : incident (Y.sign F.sense) (g F.first) (g F.last) := by rw [forward,gA,gB]; exact incident_true.2 ab
  have br : incident (Y.sign F.sense) (g F.last) (g F.right) := by rw [forward,gB,agree _ F.rightOut]; exact incident_true.2 br'
  have arcs := F.frame.links (Y.labels.symm ∘ g) (Y.read_incident qa) (Y.read_incident middle) (Y.read_incident br)
  refine ⟨g,keep,Y.of_changed_links arcs,?_⟩
  rw [←segment_join (Y.word W).path (Nat.zero_le j) (Nat.le_succ j),OpenWord.front_append,
    chart.head (Nat.lt_succ_self j) (by omega),show segment (Y.word W).path (j+1) (j+1)=[] by simp [PathWord.segment]]
  change y ∈ spread (Y.sign (RouteIndex.bond G v j))
    (OpenWord.front ((Y.word W).palette g) (segment (Y.word W).path 0 j) univ ∩ (Y.word W).palette g (v j))
  rw [bond,C.changed_inner (zone sel) ctx.oriented Y f g agree ext]
  simp only [MoveFamily.Choices.changedContact,ite_eq_right free,signEnd,gB]
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨read g agree i gA before,mem_row.2 (incident_false.2 xb)⟩,xy⟩

end Seven.LegCut
