module

public import Draft.Core.ForkPhysicalJoin
public import Draft.Core.ForkBranchPort
public import Draft.Core.ForkScans

@[expose] public section

/-! # A long run joining the two fork branches in opposite coordinates -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset PathWord InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} (complete : (legs.runIndex girth).FullRuns)
local notation "P" => fullSelection legs girth complete
local notation "v" => atIndex P
variable (T : MoveCatalog G K
    (sites (legs:=legs) (girth:=girth) (fullSelection legs girth complete))
    (arms (legs:=legs) (girth:=girth) (fullSelection legs girth complete))) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "leftBand" => leftRuns (T:=T) C
local notation "rightBand" => rightRuns (T:=T) C

include legs girth complete

theorem fork_with_span [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {n D b : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (range : (P).range=.fork D b) {e m : LegMove} (localRun : e ∈ C.openRuns) (short : ¬Spans P e)
    (run : m ∈ C.openRuns) (span : Spans P m) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes P) :
    (C.word (zone P) ctx.oriented xs last).FrontCertificate := by
  let phase := RouteIndex.bond G v (b-1)
  have single {t : LegMove} (ht : t ∈ C.openRuns) (covers : Spans P t) : t=m :=
    fork_spanning_unique T ctx d clean C failure S ends range localRun short ht covers run span
  have noShared {z : ℕ} (hz : z ∈ C.sharedVariables) : False := shared_no_span T ctx d clean C failure S ends hz run span
  obtain ⟨a,c,q,r,s,F,qOut,rOut⟩ := span_run_ports T ctx d clean C run span
  have aIn : a ∈ m.arms := F.opened.symm ▸ mem_insert_self ..
  have cIn : c ∈ m.arms := F.opened.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have opens : m.arms ⊆ C.openVariables :=
    fun _ hz => C.unconverted T (mem_filter.1 run).1 (mem_filter.1 run).2.1 (mem_filter.1 run).2.2 hz
  have extent := fork_extent range
  obtain ⟨_,positive,hi,_⟩ := fork_indices range
  obtain ⟨l0,hD⟩ := spans_iff.1 span
  have offL : m ∉ leftBand b := fun atL => by have bound := (mem_filter.1 atL).2; omega
  have offR : m ∉ rightBand b := fun atR => by have bound := (mem_filter.1 atR).2; omega
  have privateArm {M : Finset LegMove} (subset : M ⊆ C.openRuns) (other : m ∉ M) {z : ℕ} (inM : z ∈ m.arms) :
      z ∉ earlyArms M := by
    rintro hit
    obtain ⟨t,ht,arm⟩ := mem_biUnion.1 hit
    have eq := T.family.private_arms _ (mem_filter.1 (subset ht)).1 m (mem_filter.1 run).1 z arm inM
    exact other (eq ▸ ht)
  have apart : v 0≠v (P).extent := fun eq => (Nat.ne_of_lt (extent_pos P))
    ((full_index P ctx).distinct _ (Nat.zero_le _) _ (P).extent_le eq)
  have owner {z : ℕ} (atZ : ∃ t ∈ C.openRuns, Spans P t ∧ z ∈ t.arms) : z ∈ m.arms := by
    obtain ⟨t,mem,cover,arm⟩ := atZ
    exact single mem cover ▸ arm
  have left {z : ℕ} (hz : z ∈ C.openVariables) (edge : Nb G z (v 0)) : z=a ∨ z ∈ earlyArms (leftBand b) := by
    rcases (open_leaf_sources T ctx d clean C range hz).1 edge with early | h | long
    · exact Or.inr early
    · exact (noShared h).elim
    · exact Or.inl ((F.owners _ (entry_inside P (Nat.zero_le _)) _ (owner long) edge).elim And.left (fun h => (apart h.2).elim))
  have right {z : ℕ} (hz : z ∈ C.openVariables) (edge : Nb G z (v (P).extent)) : z=c ∨ z ∈ earlyArms (rightBand b) := by
    rcases (open_leaf_sources T ctx d clean C range hz).2 edge with early | h | long
    · exact Or.inr early
    · exact (noShared h).elim
    · exact Or.inl ((F.owners _ (entry_inside P le_rfl) _ (owner long) edge).elim (fun h => (apart h.2.symm).elim) And.left)
  intro f req
  obtain ⟨fl,fr⟩ := physical_halves complete T ctx d clean hK oH dH same C ok failure S ends range order f req
  obtain ⟨p,out,port⟩ := fork_port (sel:=P) (xs:=xs) (last:=last) T ctx C range
  obtain ⟨Y,zero,straight⟩ := ColourChange.start_normalization (f q) s
  let ρ := Y.labels (f r)
  let Z := Y.compose (.reflectAt ρ)
  have flip (t : Bool) : Z.sign t=!(Y.sign t) := ColourChange.reflect_sign ..
  have reflected (z : Colour) : Z.labels z=ρ-Y.labels z := rfl
  obtain ⟨U,uState,readL⟩ := fl.indexed a (opens aIn) F.left.nb (privateArm (filter_subset ..) offL aIn)
    (fun _ hz nb => left hz nb) Y (F.left.eq_dir ctx.oriented ▸ straight)
  obtain ⟨B,vState,readR⟩ := fr.indexed c (opens cIn) F.right.nb (privateArm (filter_subset ..) offR cIn)
    (fun _ hz nb => right hz nb) Z (by rw [←F.right.eq_dir ctx.oriented,flip,Y.sign_not,straight]; rfl)
  rw [flip] at vState
  have shore : incident (Y.sign s) ρ (Y.labels (f q)) := (Y.law s ..).2 (req.sarc F.shore)
  have endArc : paley ρ 0 := incident_true.1 (by simpa only [straight,zero] using shore)
  obtain ⟨y,j,k,midEdge,yIn,arc,other⟩ := OneOpen.Tables.run_fork uState vState ρ (Y.labels (f p)) endArc
  let x := Y.labels.symm y
  let base (z : ℕ) := if z=a then Y.labels.symm (OneOpen.arm j) else if z=c then Y.labels.symm (ρ-OneOpen.arm k) else f z
  have atA : Y.labels (base a)=OneOpen.arm j := by simp [base]
  have atC : Y.labels (base c)=ρ-OneOpen.arm k := by simp [base,F.apart.symm]
  have backC : Z.labels (base c)=OneOpen.arm k := by rw [reflected,atC,sub_sub_cancel]
  have stay (z : ℕ) (hz : z ∉ C.openVariables) : base z=f z := by
    have nA : z≠a := fun eq => hz (eq.symm ▸ opens aIn)
    have nC : z≠c := fun eq => hz (eq.symm ▸ opens cIn)
    simp only [base,ite_eq_right nA,ite_eq_right nC]
  have atX : Y.labels x=y := Y.labels.apply_symm_apply _
  have rawEdge : incident phase (f p) x := (Y.law phase ..).1 (atX.symm ▸ midEdge)
  apply restore_fork T ctx d clean C range order f base x stay
    (fun g ext => by rw [port,ext p out]; exact mem_row.2 rawEdge)
    (readL j x (atX.symm ▸ yIn) base stay atA)
    (fun g keeps ext => readR k x (by rwa [reflected,atX]) g ext
      (by rw [keeps c (privateArm (filter_subset ..) offL cIn),backC]))
  intro g keeps
  have fixed {z : ℕ} (l : z ∉ earlyArms (leftBand b)) (r' : z ∉ earlyArms (rightBand b)) : g z=base z :=
    keeps z (fun h => (mem_union.1 h).elim l r')
  have raw {z : ℕ} (outside : z ∉ C.openVariables) : g z=f z :=
    (fixed (fun h => outside (early_in T C (filter_subset ..) h)) (fun h => outside (early_in T C (filter_subset ..) h))).trans (stay z outside)
  have keep {z : ℕ} (hz : z ∈ m.arms) : g z=base z := fixed
    (privateArm (filter_subset ..) offL hz) (privateArm (filter_subset ..) offR hz)
  refine ⟨fun t ht cover => ?_,fun _ hz => (noShared hz).elim⟩
  have sameMove : t=m := single ht cover
  subst t
  apply F.links g
  · apply (Y.law s ..).1
    change incident (Y.sign s) (Y.labels (g q)) (Y.labels (g a))
    rw [straight,raw qOut,zero,keep aIn,atA]
    exact incident_true.2 (fork_anchors ρ j).1
  · apply (Y.law s ..).1
    change incident (Y.sign s) (Y.labels (g a)) (Y.labels (g c))
    rw [straight,keep aIn,atA,keep cIn,atC]
    exact incident_true.2 arc
  · apply (Y.law s ..).1
    change incident (Y.sign s) (Y.labels (g c)) (Y.labels (g r))
    rw [straight,keep cIn,atC,raw rOut]
    exact incident_true.2 (fork_anchors ρ k).2

end Seven.LegCut
