module

public import Draft.Core.SpanningFrame
public import Draft.Core.TruncatedPhysical

@[expose] public section

/-! # A physical truncation with its distinguished run alone -/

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

private theorem arm_edge : ∀ j : OneOpen.Slot, paley 0 (OneOpen.arm j) := by decide +kernel

theorem isolated_truncation [OneOpen.Truncated.EndRows fixedRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G)
    (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) {k l : ℕ} (shape : sel.range=.truncation k l)
    {m : LegMove} (run : m ∈ C.openRuns) (low : lowSite sel m=k) (high : highSite sel m=l)
    (only : C.openVariables=m.arms) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  have positive := (sel.anchor_start shape).1
  have total := sel.truncation_extent shape
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  have bySite := site_order sel m
  rw [low,high] at bySite
  obtain ⟨a,b,q,r,s,F,qOff,rOff⟩ := indexed_run_ports T ctx d clean C run bySite
  have aOpen : a ∈ C.openVariables := by rw [only,F.opened]; simp
  have bOpen : b ∈ C.openVariables := by rw [only,F.opened]; simp
  have ident {i j : ℕ} (hi : i ≤ sel.extent) (hj : j ≤ sel.extent) (eq : v i=v j) : i=j :=
    (full_index sel ctx).distinct _ (hi.trans sel.extent_le) _ (hj.trans sel.extent_le) eq
  have absent {i p : ℕ} (hi : i<k) (active : p ∈ C.openVariables) (near : Nb G p (v i)) : False := by
    have bd : i ≤ sel.extent := by omega
    rcases F.owners _ (entry_inside sel bd) _ (only ▸ active) near with ⟨_,atK⟩ | ⟨_,atL⟩
    · have eq := ident bd (by omega) atK
      omega
    · have eq := ident bd total.ge atL
      omega
  have terminal (p : ℕ) (diff : p≠b) (near : Nb G p (v l)) (active : p ∈ C.openVariables) : False := by
    rcases F.owners _ (entry_inside sel total.ge) _ (only ▸ active) near with ⟨_,atK⟩ | ⟨atB,_⟩
    · have eq := ident total.ge (by omega) atK
      omega
    · exact diff atB
  have leaf := closed_start T ctx d clean hK oH dH same C ok (fun _ hz edge => absent positive hz edge)
  have regular (i : ℕ) (_ : 0 < i) (hi : i<k) : sel.range.BeforeRun i ∧
      ∀ p, Interior G V (v i) p → p ∉ C.openVariables := by
    refine ⟨by rw [shape]; exact hi,?_⟩
    rintro p ⟨_,_,_,_,star,_,_⟩ live
    exact absent hi live star.nb₃.symm
  have mark (big : 1<k) (p : ℕ) (on : Interior G V (v (k-1)) p) : p ∈ C.arms := by
    obtain ⟨small,barrier,free⟩ := truncation_barrier (sel:=sel) ctx shape
    exact marked_at_barrier T ctx d clean hK oH dH same C ok (by omega) small barrier free on
      ((regular _ (by omega) (by omega)).2 _ on)
  apply truncated_finish T ctx d clean hK oH dH same C ok failure S ends shape gap aOpen bOpen
    F.left F.right F.shore terminal order
  intro f required Y zero straight
  obtain ⟨U,size,draw⟩ := six_before_cut T ctx d clean hK oH dH same C ok order Y f required
    positive (by omega) leaf regular mark
  refine ⟨U,size,?_⟩
  intro j B x ab br' atX
  let g := Function.update (Function.update (Y.labels ∘ f) a (OneOpen.arm j)) b B
  have keep (z : ℕ) (off : z ∉ C.openVariables) : g z=Y.labels (f z) := by
    have za : z≠a := fun eq => off (eq.symm ▸ aOpen)
    have zb : z≠b := fun eq => off (eq.symm ▸ bOpen)
    exact (Function.update_of_ne zb ..).trans (Function.update_of_ne za ..)
  have gA : g a=OneOpen.arm j := (Function.update_of_ne F.apart ..).trans (Function.update_self ..)
  have gB : g b=B := Function.update_self ..
  have qa : incident (Y.sign s) (g q) (g a) := by rw [straight,keep q qOff,zero,gA]; exact incident_true.2 (arm_edge j)
  have ab' : incident (Y.sign s) (g a) (g b) := by rw [straight,gA,gB]; exact incident_true.2 ab
  have br'' : incident (Y.sign s) (g b) (g r) := by rw [straight,gB,keep r rOff]; exact incident_true.2 br'
  let base := Y.labels.symm ∘ g
  have three := (chain_maps m base).1 (F.links base (Y.read_incident qa) (Y.read_incident ab') (Y.read_incident br''))
  have edgeMap : QMap (C.word (zone sel) ctx.oriented xs last).links base := by
    apply C.run_links_map (zone sel) ctx.oriented base
    exact fun _ hx => ⟨m,(mem_filter.1 run).1,(mem_filter.1 run).2.1,only ▸ hx,three⟩
  exact ⟨g,keep,gA,gB,Y.of_changed_links edgeMap,draw g keep atX⟩

end Seven.LegCut
