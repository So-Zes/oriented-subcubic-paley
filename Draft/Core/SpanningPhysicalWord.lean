module

public import Draft.Core.OneOpenTransfer
public import Draft.Core.SingleOpenEnd
public import Draft.Core.SpanningFrame

@[expose] public section

/-! # The actual full word with a single spanning run -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset PathWord InducedClusters MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

private theorem normalized_arm : ∀ j : OneOpen.Slot, paley 0 (OneOpen.arm j) := by decide +kernel

theorem spanning_physical [OneOpen.Tables scalarRows] (ok : (reduction T ctx d clean hK oH dH same).Admissible ps) (full : sel.Entire)
    {m : LegMove} (run : m ∈ C.openRuns) (span : Spans sel m) (only : C.openVariables=m.arms)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  obtain ⟨a,b,q,r,s,F⟩ := spanning_frame T ctx d clean C run span only xs last
  obtain ⟨aOpen,bOpen⟩ : a ∈ C.openVariables ∧ b ∈ C.openVariables := by rw [F.opened]; simp
  have first := entry_inside sel (i:=0) (Nat.zero_le _)
  have lastOn := entry_inside sel (i:=sel.extent) le_rfl
  have positive := extent_pos sel
  have eqIndex {i j : ℕ} (hi : i ≤ sel.extent) (hj : j ≤ sel.extent) (eq : v i=v j) : i=j :=
    (full_index sel ctx).distinct _ (hi.trans sel.extent_le) _ (hj.trans sel.extent_le) eq
  have apart : v 0≠v sel.extent := fun h => (Nat.ne_of_lt positive) (eqIndex (Nat.zero_le _) le_rfl h)
  have regular (i : ℕ) (lo : 0 < i) (hi : i<sel.extent) : sel.range.BeforeRun i ∧
      ∀ a, Interior G V (v i) a → a ∉ C.openVariables := by
    refine ⟨full.before _,?_⟩
    rintro z ⟨on,_,p,t,S,_,_⟩ mark
    rcases F.owners _ on z mark S.nb₃.symm with ⟨_,atZero⟩ | ⟨_,atLast⟩
    · exact (Nat.ne_of_gt lo) (eqIndex hi.le (Nat.zero_le _) atZero)
    · exact (Nat.ne_of_lt hi) (eqIndex hi.le le_rfl atLast)
  have stars := endpoint_stars sel ctx
  have frontShape := single_end_mark T ctx d clean hK oH dH same C ok
    (Or.inl (entry_pos sel ctx (i:=0) (Nat.zero_le _))) (full.before _) first
    (entry_inside sel (i:=1) (by omega)) stars.1 aOpen F.left.nb (fun z hz nb =>
      ((F.owners _ first z hz nb).resolve_right (fun x => apart x.2)).1)
  have backShape := single_end_mark T ctx d clean hK oH dH same C ok
    (Or.inr (entry_pos sel ctx (i:=sel.extent) le_rfl)) (full.before _) lastOn
    (entry_inside sel (i:=sel.extent-1) (Nat.sub_le ..)) stars.2 bOpen F.right.nb (fun z hz nb =>
      ((F.owners _ lastOn z hz nb).resolve_left (fun x => apart.symm x.2)).1)
  apply OpenWord.certificate_of_normalized
  intro f required
  obtain ⟨Y,origin,straight⟩ := ColourChange.start_normalization (f q) s
  have rq : paley (Y.labels (f r)) 0 := by
    have h := (Y.law s (f r) (f q)).2 (required.sarc F.shore)
    change incident (Y.sign s) _ _ at h
    simpa only [straight,origin,incident_true] using h
  obtain ⟨body,ls,path,finish,legal,_,reads⟩ := complete_path_letters T ctx d clean hK oH dH same C ok order
    Y f required regular
  obtain ⟨M,mSize,left⟩ := single_end_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f required aOpen frontShape
  obtain ⟨E,e,right⟩ := single_end_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f required bOpen backShape
  refine ⟨Y,OneOpen.run_transfer path mSize e legal rq ?_⟩
  intro j x y step exit' ending permit
  let g := Function.update (Function.update (Y.labels ∘ f) a (OneOpen.arm j)) b y
  have keep (z : ℕ) (free : z ∉ C.openVariables) : g z=Y.labels (f z) := by
    rw [show g z=Function.update (Y.labels ∘ f) a (OneOpen.arm j) z from
      Function.update_of_ne (fun (eq : z=b) => free (eq.symm ▸ bOpen)) ..]
    exact Function.update_of_ne (fun (eq : z=a) => free (eq.symm ▸ aOpen)) ..
  have putA : g a=OneOpen.arm j := (Function.update_of_ne F.apart ..).trans (Function.update_self ..)
  have putB : g b=y := Function.update_self ..
  have lq : incident (Y.sign s) (g q) (g a) := by
    rw [straight,keep q F.outside₁,origin,putA]
    exact incident_true.2 (normalized_arm j)
  have middle : incident (Y.sign s) (g a) (g b) := by
    rw [straight,putA,putB]
    exact incident_true.2 step
  have hr : incident (Y.sign s) (g b) (g r) := by
    rw [straight,putB,keep r F.outside₂]
    exact incident_true.2 exit'
  have links := F.links (Y.labels.symm ∘ g) (Y.read_incident lq) (Y.read_incident middle) (Y.read_incident hr)
  refine ⟨g,keep,Y.of_changed_links links,?_,reads g keep,?_⟩
  · simpa only [left g keep,←F.left.eq_dir ctx.oriented,straight,putA] using
      (Finset.Subset.rfl : row true (OneOpen.arm j) ∩ M ⊆ _)
  · change x ∈ (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g last
    have back := (congrArg ((Y.word (C.word (zone sel) ctx.oriented xs last)).palette g) finish).trans (right g keep)
    rw [back,←F.right.eq_dir ctx.oriented,Y.sign_not,straight,putB]
    exact mem_inter.2 ⟨mem_row.2 (incident_false.2 ending),permit⟩

end Seven.LegCut
