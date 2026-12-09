module

public import Draft.Core.SharedTruncatedPhysical
public import Draft.Core.IndexedGap
public import Draft.Core.LeafRunGroups
public import Draft.Core.WordLinkCover

@[expose] public section

/-! # Feeding completed runs and a retained shared arm to the E suffix -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

private theorem at_zero : ∀ j : OneOpen.Slot, paley 0 (OneOpen.arm j) := by decide +kernel

include d clean in
theorem shared_front_of_history [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {n : ℕ} (failure : CoreFailure n G)
    (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) {k l D : ℕ} (shape : sel.range=.truncation k l)
    {m : LegMove} (run : m ∈ C.openRuns) (low : lowSite sel m=k) (high : highSite sel m=l) (shared : D ∈ C.sharedVariables)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (history : ∀ (f : ℕ → Colour), QMap C.conditions f → ∀ Y : ColourChange, Y.sign (dir G D (v 0))=true →
      ∃ U, OneOpen.Covered (Y.sign (RouteIndex.bond G v (k-1))) false U ∧
        (Y.word (C.word (zone sel) ctx.oriented xs last)).IndexedDraw (Y.labels ∘ f)
          (earlyArms (C.openRuns.erase m)) (Y.graph (earlyLinks (C.openRuns.erase m))) k D U) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  let earlier := earlyArms (C.openRuns.erase m)
  let L := earlyLinks (C.openRuns.erase m)
  have sub : earlier ⊆ C.openVariables := early_in T C (erase_subset ..)
  have separate : Disjoint m.arms earlier := early_clear T C run
  have total := sel.truncation_extent shape
  have positive := (sel.anchor_start shape).1
  have first := entry_inside sel (i:=0) (Nat.zero_le _)
  have lastOn := entry_inside sel (i:=l) total.ge
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  have orderM := site_order sel m
  rw [low,high] at orderM
  obtain ⟨a,b,r,q,s,F,rOff,qOff⟩ := indexed_run_ports T ctx d clean C run orderM
  have nameD : C.sharedVariables={D} := eq_singleton_iff_unique_mem.2
    ⟨shared,fun z h => shared_unique T ctx d clean C failure S ends h shared⟩

  have dOpen := (mem_sdiff.1 shared).1
  have notRun {t : LegMove} (ht : t ∈ C.openRuns) : D ∉ t.arms :=
    fun h => (mem_sdiff.1 shared).2 (mem_biUnion.2 ⟨t,ht,h⟩)
  have dKept : D ∉ earlier := by
    intro bad
    obtain ⟨t,ht,member⟩ := mem_biUnion.1 bad
    exact notRun (mem_erase.1 ht).2 member
  have inAll {z : ℕ} (h : z ∈ m.arms) : z ∈ C.openVariables :=
    C.unconverted T (mem_filter.1 run).1 (mem_filter.1 run).2.1 (mem_filter.1 run).2.2 h
  have am : a ∈ m.arms := F.opened.symm ▸ mem_insert_self ..
  have bm : b ∈ m.arms := F.opened.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have liveA : a ∈ C.openVariables := inAll am
  have liveB : b ∈ C.openVariables := inAll bm
  obtain ⟨_,outer,δ,star,startD,endD,wire,_,out⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean)
    (C:=C) failure S ends shared
  have outerOff : outer ∉ C.openVariables := fun h => out (mem_sdiff.1 h).1
  rw [total] at star endD
  have ident {i j : ℕ} (hi : i ≤ sel.extent) (hj : j ≤ sel.extent) (eq : v i=v j) : i=j :=
    (full_index sel ctx).distinct _ (hi.trans sel.extent_le) _ (hj.trans sel.extent_le) eq
  have distinct : v 0≠v l := fun eq => by have h := ident (Nat.zero_le _) total.ge eq; omega
  have offD := (zone sel).outside _ (mem_sdiff.1 dOpen).1
  obtain ⟨_,mixed,_,_⟩ := failure.double_arm S ends girth ctx.tree offD ((zone sel).sites first)
    ((zone sel).sites lastOn) distinct startD.nb endD.nb
  have dA : D≠a := fun eq => notRun run (eq.symm ▸ am)
  have dB : D≠b := fun eq => notRun run (eq.symm ▸ bm)
  apply shared_truncated_finish ctx C failure S ends (outer:=outer) shape gap liveA liveB dOpen dB
    F.left F.right F.shore endD mixed order
  intro f required Y e _ straight zero _
  have directed : Y.sign (dir G D (v 0))=true := (congrArg Y.sign (startD.eq_dir ctx.oriented).symm).trans straight
  obtain ⟨U,live,reach⟩ := history f required Y directed
  have off {z : ℕ} (h : z ∈ C.openVariables) : z ∉ V := fun within =>
    (zone sel).outside _ (mem_sdiff.1 h).1 ((zone sel).sites within)
  have atEnd := (endpoint_types sel ctx (extent_pos sel) (off liveB) (off dOpen)).2
  rw [total] at atEnd
  have δs := (F.right.eq_dir ctx.oriented).trans ((atEnd F.right.nb endD.nb).trans (endD.eq_dir ctx.oriented).symm)
  have reversed : Y.sign s=false := by
    have h := congrArg Y.sign δs
    rw [Y.sign_not,straight] at h
    exact Bool.not_inj (y:=false) h
  have signs := internal_signs sel ctx positive (show k<sel.extent by omega) F.left.nb
  have type0 : Y.sign (RouteIndex.bond G v (k-1))=false :=
    (congrArg Y.sign (signs.2.trans (signs.1.symm.trans (F.left.eq_dir ctx.oriented).symm))).trans reversed
  refine ⟨U,type0 ▸ live,?_⟩
  intro j A B x ar qb ba hx
  let seed (z : ℕ) := if z=D then OneOpen.arm j else if z=a then A else if z=b then B else Y.labels (f z)
  have sD : seed D=OneOpen.arm j := by simp [seed]
  have sA : seed a=A := by simp [seed,dA.symm]
  have sB : seed b=B := by simp [seed,dB.symm,F.apart.symm]
  have outside (z : ℕ) (hz : z ∉ C.openVariables) : seed z=Y.labels (f z) := by
    have clear {t : ℕ} (h : t ∈ C.openVariables) : z≠t := fun eq => hz (eq.symm ▸ h)
    simp only [seed,ite_eq_right (clear dOpen),ite_eq_right (clear liveA),ite_eq_right (clear liveB)]
  obtain ⟨g,stays,old,atCut⟩ := reach j x hx seed outside sD
  have keep (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) :=
    (stays z (fun h => hz (sub h))).trans (outside z hz)
  have safe {z : ℕ} (h : z ∈ m.arms) : z ∉ earlier := fun bad => disjoint_left.1 separate h bad
  have gD := (stays D dKept).trans sD
  have gA := (stays a (safe am)).trans sA
  have gB := (stays b (safe bm)).trans sB
  have ra : incident (Y.sign s) (g r) (g a) := by rw [reversed,keep r rOff,gA]; exact incident_false.2 ar
  have ab : incident (Y.sign s) (g a) (g b) := by rw [reversed,gA,gB]; exact incident_false.2 ba
  have bq : incident (Y.sign s) (g b) (g q) := by rw [reversed,gB,keep q qOff]; exact incident_false.2 qb
  have attached : incident (Y.sign (!δ)) (g D) (g outer) := by
    rw [Y.sign_not,straight,gD,keep outer outerOff,zero]
    exact incident_false.2 (at_zero j)
  let base := Y.labels.symm ∘ g
  have chain := F.links base (Y.read_incident ra) (Y.read_incident ab) (Y.read_incident bq)
  have recovers : Y.labels ∘ base=g := by funext z; exact Y.labels.apply_symm_apply _
  have previous : QMap L base := (Y.qmap _ _).1 (recovers.symm ▸ old)
  have maps := C.mixed_links (xs:=xs) (last:=last) (zone sel) ctx.oriented base (fun t ht => by
    by_cases eq : t=m
    · exact eq.symm ▸ chain
    · exact fun e he => previous e (mem_biUnion.2 ⟨t,mem_erase.2 ⟨eq,ht⟩,he⟩))
    (fun z hz => (mem_singleton.1 (nameD ▸ hz)).symm ▸
      ⟨_,first,_,lastOn,_,_,star,wire,Y.read_incident attached⟩)
  exact ⟨g,keep,gD,gA,gB,Y.of_changed_links maps,atCut⟩

end Seven.LegCut
