module

public import Draft.Core.ForkPhysicalJoin
public import Draft.Core.ForkBranchPort
public import Draft.Core.ForkScans

@[expose] public section

/-! # A fork with private short runs and at most one shared arm -/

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

theorem fork_without_span [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {n D b : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (range : (P).range=.fork D b) (short : ∀ m ∈ C.openRuns, ¬Spans P m)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes P) : (C.word (zone P) ctx.oriented xs last).FrontCertificate := by
  let W := C.word (zone P) ctx.oriented xs last
  let phase := RouteIndex.bond G v (b-1)
  intro f req
  obtain ⟨l,r⟩ := physical_halves complete T ctx d clean hK oH dH same C ok failure S ends range order f req
  obtain ⟨p,outer,port⟩ := fork_port (sel:=P) (xs:=xs) (last:=last) T ctx C range
  have palette {x : Colour} (edge : incident phase (f p) x) (g : ℕ → Colour)
      (same : ∀ z, z ∉ C.openVariables → g z=f z) : x ∈ W.palette g (v b) := by
    rw [port,same p outer]
    exact mem_row.2 edge
  have sources {z : ℕ} (var : z ∈ C.openVariables) :
      (Nb G z (v 0) → z ∈ earlyArms (leftBand b) ∨ z ∈ C.sharedVariables) ∧
      (Nb G z (v (P).extent) → z ∈ earlyArms (rightBand b) ∨ z ∈ C.sharedVariables) := by
    obtain ⟨a,b'⟩ := open_leaf_sources T ctx d clean C range var
    have denied : ¬∃ m ∈ C.openRuns, Spans P m ∧ z ∈ m.arms :=
      fun ⟨m,hm,sp,_⟩ => short m hm sp
    exact ⟨fun edge => (a edge).imp id (fun h => h.resolve_right denied),
      fun edge => (b' edge).imp id (fun h => h.resolve_right denied)⟩
  by_cases shared : C.sharedVariables.Nonempty
  · obtain ⟨a,used⟩ := shared
    have only {z : ℕ} (h : z ∈ C.sharedVariables) : z=a := shared_unique T ctx d clean C failure S ends h used
    have active := (mem_sdiff.1 used).1
    have off (M : Finset LegMove) (sub : M ⊆ C.openRuns) : a ∉ earlyArms M := by
      rintro hit
      obtain ⟨m,hm,atA⟩ := mem_biUnion.1 hit
      exact (mem_sdiff.1 used).2 (mem_biUnion.2 ⟨m,sub hm,atA⟩)
    obtain ⟨_,q,s,star,la,ra,wire,_,noQ⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) failure S ends used
    obtain ⟨Y,origin,straight⟩ := ColourChange.start_normalization (f q) s
    obtain ⟨U,first,readL⟩ := l.indexed a active la.nb (off _ (filter_subset ..))
      (fun _ hz near => ((sources hz).1 near).symm.imp only id) Y (la.eq_dir ctx.oriented ▸ straight)
    obtain ⟨V,lastState,readR⟩ := r.indexed a active ra.nb (off _ (filter_subset ..))
      (fun _ hz near => ((sources hz).2 near).symm.imp only id) Y (ra.eq_dir ctx.oriented ▸ straight)
    obtain ⟨c,j,near,inU,inV⟩ := OneOpen.Tables.shared_fork first lastState (Y.labels (f p))
    let x := Y.labels.symm c
    let base := Function.update f a (Y.labels.symm (OneOpen.arm j))
    have fixed (z : ℕ) (hz : z ∉ C.openVariables) : base z=f z :=
      Function.update_of_ne (fun (eq : z=a) => hz (eq.symm ▸ active)) ..
    have atA : Y.labels (base a)=OneOpen.arm j := by rw [show base a=_ from Function.update_self ..,Equiv.apply_symm_apply]
    have atX : Y.labels x=c := Y.labels.apply_symm_apply _
    have edge := (Y.law phase (f p) x).1 (atX.symm ▸ near)
    apply restore_fork T ctx d clean C range order f base x fixed (palette edge)
      (readL j x (atX.symm ▸ inU) base fixed atA)
      (fun g stays ext => readR j x (atX.symm ▸ inV) g ext (by rw [stays a (off _ (filter_subset ..)),atA]))
    intro g equal
    refine ⟨fun m hm sp => (short m hm sp).elim,?_⟩
    intro v' h
    have sameArm : v'=a := only h
    subst v'
    have miss {w : ℕ} (a : w ∉ earlyArms (leftBand b)) (b' : w ∉ earlyArms (rightBand b)) :
        w ∉ earlyArms (leftBand b)∪earlyArms (rightBand b) := fun h => (mem_union.1 h).elim a b'
    have gA : Y.labels (g a)=OneOpen.arm j := by rw [equal a (miss (off _ (filter_subset ..)) (off _ (filter_subset ..))),atA]
    have qOut : q ∉ C.openVariables := fun h => noQ (mem_sdiff.1 h).1
    have gQ : Y.labels (g q)=0 := by
      rw [equal q (miss (fun h => qOut (early_in T C (filter_subset ..) h))
        (fun h => qOut (early_in T C (filter_subset ..) h))),fixed q qOut,origin]
    refine ⟨v 0,entry_inside P (Nat.zero_le _),v (P).extent,entry_inside P le_rfl,q,!s,star,wire,(Y.law (!s) ..).1 ?_⟩
    change incident (Y.sign (!s)) (Y.labels (g a)) (Y.labels (g q))
    rw [Y.sign_not,straight,gA,gQ]
    exact incident_false.2 (fork_anchors 0 j).1
  · have absent {z : ℕ} (h : z ∈ C.sharedVariables) : False := shared ⟨z,h⟩
    obtain ⟨U,width,readL⟩ := l.closed (fun _ hz near => ((sources hz).1 near).resolve_right absent)
    obtain ⟨B,width',readR⟩ := r.closed (fun _ hz near => ((sources hz).2 near).resolve_right absent)
    obtain ⟨x,hx,hit,edge⟩ := fork_six width width' phase (f p)
    exact restore_fork T ctx d clean C range order f f x (fun _ _ => rfl) (palette edge) (readL x hx f (fun _ _ => rfl))
      (fun g _ ext => readR x hit g ext) (fun _ _ => ⟨fun m hm sp => (short m hm sp).elim,fun _ h => (absent h).elim⟩)

end Seven.LegCut
