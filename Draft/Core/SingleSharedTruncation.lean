module

public import Draft.Core.SharedTruncatedPhysical
public import Draft.Core.PhysicalOnePrefix
public import Draft.Core.WordLinkCover

@[expose] public section

/-! # A shared arm and the distinguished run with no earlier run -/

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

private theorem trunc_shared_origin : ∀ j : OneOpen.Slot, paley 0 (OneOpen.arm j) := by decide +kernel

theorem single_shared_truncation [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G)
    (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) {k l D : ℕ} (shape : sel.range=.truncation k l)
    {m : LegMove} (runs : C.openRuns={m}) (low : lowSite sel m=k) (high : highSite sel m=l) (shared : D ∈ C.sharedVariables)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  have total := sel.truncation_extent shape
  have positive := (sel.anchor_start shape).1
  have first := entry_inside sel (i:=0) (Nat.zero_le _)
  have lastOn := entry_inside sel (i:=l) total.ge
  have run : m ∈ C.openRuns := runs.symm ▸ mem_singleton_self _
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  have orderM := site_order sel m
  rw [low,high] at orderM
  obtain ⟨a,b,r,q,s,F,rOff,qOff⟩ := indexed_run_ports T ctx d clean C run orderM
  have nameD : C.sharedVariables={D} := eq_singleton_iff_unique_mem.2
    ⟨shared,fun z h => shared_unique T ctx d clean C failure S ends h shared⟩
  have cover := C.open_partition
  rw [nameD,runs,singleton_biUnion,singleton_union] at cover
  have dOpen := (mem_sdiff.1 shared).1
  have notRun : D ∉ m.arms := fun h => (mem_sdiff.1 shared).2 (mem_biUnion.2 ⟨m,run,h⟩)
  have am : a ∈ m.arms := F.opened.symm ▸ mem_insert_self ..
  have bm : b ∈ m.arms := F.opened.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have liveA : a ∈ C.openVariables := cover.symm ▸ mem_insert_of_mem am
  have liveB : b ∈ C.openVariables := cover.symm ▸ mem_insert_of_mem bm
  obtain ⟨_,outer,δ,star,startD,endD,wire,_,out⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean)
    (C:=C) failure S ends shared
  have outerOff : outer ∉ C.openVariables := fun h => out (mem_sdiff.1 h).1
  rw [total] at star endD
  have ident {i j : ℕ} (hi : i ≤ sel.extent) (hj : j ≤ sel.extent) (eq : v i=v j) : i=j :=
    (full_index sel ctx).distinct _ (hi.trans sel.extent_le) _ (hj.trans sel.extent_le) eq
  have distinct : v 0≠v l := fun eq => by have h := ident (Nat.zero_le _) total.ge eq; omega
  have offD := (zone sel).outside _ (mem_sdiff.1 dOpen).1
  obtain ⟨_,mixed,_,whereD⟩ := failure.double_arm S ends girth ctx.tree offD ((zone sel).sites first)
    ((zone sel).sites lastOn) distinct startD.nb endD.nb
  have one {i z : ℕ} (hi : i<k) (active : z ∈ C.openVariables) (near : Nb G z (v i)) : z=D := by
    rcases mem_insert.1 (cover ▸ active) with yes | inRun
    · exact yes
    · have bound : i ≤ sel.extent := by omega
      rcases F.owners _ (entry_inside sel bound) _ inRun near with ⟨_,atK⟩ | ⟨_,atL⟩
      · have h := ident bound (by omega) atK
        omega
      · have h := ident bound total.ge atL
        omega
  have room : sel.range.BeforeRun (pos sel (v 0)) := by rw [entry_pos sel ctx (Nat.zero_le _),shape]; exact positive
  have leaf := single_end_mark T ctx d clean hK oH dH same C ok
    (Or.inl (entry_pos sel ctx (i:=0) (Nat.zero_le _))) room first (entry_inside sel (i:=1) (by omega))
    (endpoint_stars sel ctx).1 dOpen startD.nb (fun _ h near => one positive h near)
  have regular (i : ℕ) (lo : 0 < i) (hi : i<k) : sel.range.BeforeRun i ∧
      ∀ z, Interior G V (v i) z → z ∉ C.openVariables := by
    refine ⟨by rw [shape]; exact hi,?_⟩
    rintro z ⟨on,_,_,_,slots,_,_⟩ used
    have eq := one hi used slots.nb₃.symm
    have cases' := (whereD _ ((zone sel).sites on)).1 (eq ▸ slots.nb₃.symm)
    rcases cases' with firstEq | endEq
    · have h := ident (by omega) (Nat.zero_le _) firstEq
      omega
    · have h := ident (by omega) total.ge endEq
      omega
  have mark (big : 1<k) (p : ℕ) (on : Interior G V (v (k-1)) p) : p ∈ C.arms := by
    obtain ⟨small,barrier,apart⟩ := truncation_barrier (sel:=sel) ctx shape
    exact marked_at_barrier T ctx d clean hK oH dH same C ok (by omega) small barrier apart on
      ((regular _ (by omega) (by omega)).2 _ on)
  have dA : D≠a := fun eq => notRun (eq.symm ▸ am)
  have dB : D≠b := fun eq => notRun (eq.symm ▸ bm)
  apply shared_truncated_finish ctx C failure S ends (outer:=outer) shape gap liveA liveB dOpen dB
    F.left F.right F.shore endD mixed order
  intro f required Y e _ straight zero _
  have directed : Y.sign (dir G D (v 0))=true := (congrArg Y.sign (startD.eq_dir ctx.oriented).symm).trans straight
  obtain ⟨U,live,reach⟩ := one_before_cut T ctx d clean hK oH dH same C ok order Y f required
    positive (by omega) dOpen leaf directed regular mark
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
  let g (z : ℕ) := if z=D then OneOpen.arm j else if z=a then A else if z=b then B else Y.labels (f z)
  have gD : g D=OneOpen.arm j := by simp [g]
  have gA : g a=A := by simp [g,dA.symm]
  have gB : g b=B := by simp [g,dB.symm,F.apart.symm]
  have keep (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) := by
    have clear {t : ℕ} (h : t ∈ C.openVariables) : z≠t := fun eq => hz (eq.symm ▸ h)
    simp only [g,ite_eq_right (clear dOpen),ite_eq_right (clear liveA),ite_eq_right (clear liveB)]
  have ra : incident (Y.sign s) (g r) (g a) := by rw [reversed,keep r rOff,gA]; exact incident_false.2 ar
  have ab : incident (Y.sign s) (g a) (g b) := by rw [reversed,gA,gB]; exact incident_false.2 ba
  have bq : incident (Y.sign s) (g b) (g q) := by rw [reversed,gB,keep q qOff]; exact incident_false.2 qb
  have attached : incident (Y.sign (!δ)) (g D) (g outer) := by
    rw [Y.sign_not,straight,gD,keep outer outerOff,zero]
    exact incident_false.2 (trunc_shared_origin j)
  let base := Y.labels.symm ∘ g
  have chain := F.links base (Y.read_incident ra) (Y.read_incident ab) (Y.read_incident bq)
  have maps := C.mixed_links (xs:=xs) (last:=last) (zone sel) ctx.oriented base
    (fun t ht => (mem_singleton.1 (runs ▸ ht)).symm ▸ chain)
    (fun z hz => (mem_singleton.1 (nameD ▸ hz)).symm ▸
      ⟨_,first,_,lastOn,_,_,star,wire,Y.read_incident attached⟩)
  exact ⟨g,keep,gD,gA,gB,Y.of_changed_links maps,reach g keep j gD hx⟩

end Seven.LegCut
