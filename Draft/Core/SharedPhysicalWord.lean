module

public import Draft.Core.OneOpenTransfer
public import Draft.Core.SingleOpenEnd

@[expose] public section

/-! # The actual full word with one shared arm

The two mixed leaves determine the final sign. Only the shared arm is
recoloured in the exterior assignment returned by the one-open table.
-/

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

private theorem arm_colours : ∀ j : OneOpen.Slot, paley 0 (OneOpen.arm j) := by decide +kernel

theorem shared_physical [OneOpen.Tables scalarRows] {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (ok : (reduction T ctx d clean hK oH dH same).Admissible ps) (full : sel.Entire) {a : ℕ}
    (shared : a ∈ C.sharedVariables) (only : C.openVariables={a})
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  obtain ⟨_,q,s,star,atFirst,atLast,wire,_,away⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean)
    (C:=C) failure S ends shared
  have active : a ∈ C.openVariables := only.symm ▸ mem_singleton_self _
  have first := entry_inside sel (i:=0) (Nat.zero_le _)
  have lastOn := entry_inside sel (i:=sel.extent) le_rfl
  have sole {z : ℕ} (hz : z ∈ C.openVariables) : z=a := mem_singleton.1 (only ▸ hz)
  have positive := extent_pos sel
  have eqIndex {i j : ℕ} (hi : i ≤ sel.extent) (hj : j ≤ sel.extent) (eq : v i=v j) : i=j :=
    (full_index sel ctx).distinct _ (hi.trans sel.extent_le) _ (hj.trans sel.extent_le) eq
  have diff : v 0≠v sel.extent := fun h => (Nat.ne_of_lt positive) (eqIndex (Nat.zero_le _) le_rfl h)
  have outside := (zone sel).outside _ (mem_sdiff.1 active).1
  obtain ⟨_,mixed,_,whereOn⟩ := failure.double_arm S ends girth ctx.tree outside ((zone sel).sites first)
    ((zone sel).sites lastOn) diff atFirst.nb atLast.nb
  have regular (i : ℕ) (lo : 0 < i) (hi : i<sel.extent) : sel.range.BeforeRun i ∧
      ∀ b, Interior G V (v i) b → b ∉ C.openVariables := by
    refine ⟨full.before _,?_⟩
    rintro b ⟨on,_,p,r,S',_,_⟩ used
    have sameArm : b=a := sole used
    subst b
    rcases (whereOn _ ((zone sel).sites on)).1 S'.nb₃.symm with eq | eq
    · exact (Nat.ne_of_gt lo) (eqIndex hi.le (Nat.zero_le _) eq)
    · exact (Nat.ne_of_lt hi) (eqIndex hi.le le_rfl eq)
  have stars := endpoint_stars sel ctx
  have frontShape := single_end_mark T ctx d clean hK oH dH same C ok
    (Or.inl (entry_pos sel ctx (i:=0) (Nat.zero_le _))) (full.before _) first
    (entry_inside sel (i:=1) (by omega)) stars.1 active atFirst.nb (fun _ hb _ => sole hb)
  have backShape := single_end_mark T ctx d clean hK oH dH same C ok
    (Or.inr (entry_pos sel ctx (i:=sel.extent) le_rfl)) (full.before _) lastOn
    (entry_inside sel (i:=sel.extent-1) (Nat.sub_le ..)) stars.2 active atLast.nb (fun _ hb _ => sole hb)
  have finalBond := mixed_final_bond (T:=T) (ctx:=ctx) (C:=C) mixed backShape
  apply OpenWord.certificate_of_normalized
  intro f required
  obtain ⟨Y,origin,straight⟩ := ColourChange.start_normalization (f q) s
  obtain ⟨body,ls,path,finish,legal,scan,reads⟩ := complete_path_letters T ctx d clean hK oH dH same C ok order
    Y f required regular
  obtain ⟨M,m,left⟩ := single_end_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f required active frontShape
  obtain ⟨E,e,right⟩ := single_end_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f required active backShape
  refine ⟨Y,OneOpen.shared_transfer path m e legal ?_ ?_⟩
  · rw [scan,finalBond,Y.sign_not,←atLast.eq_dir ctx.oriented,straight,Bool.not_true]
  · intro j x near permit
    let g := Function.update (Y.labels ∘ f) a (OneOpen.arm j)
    have keep (z : ℕ) (clear : z ∉ C.openVariables) : g z=Y.labels (f z) :=
      Function.update_of_ne (fun (eq : z=a) => clear (eq.symm ▸ active)) ..
    have chosen : g a=OneOpen.arm j := Function.update_self ..
    have clearQ : q ∉ C.openVariables := fun hit => away (mem_sdiff.1 hit).1
    have gq : g q=0 := (keep q clearQ).trans origin
    have wireOk : incident (Y.sign (!s)) (g a) (g q) := by
      rw [Y.sign_not,straight,chosen,gq]
      exact incident_false.2 (arm_colours j)
    have links := C.shared_links_map (xs:=xs) (last:=last) (zone sel) ctx.oriented star first lastOn wire only
      (Y.labels.symm ∘ g) (Y.read_incident wireOk)
    refine ⟨g,keep,Y.of_changed_links links,?_,reads g keep,?_⟩
    · simpa only [left g keep,←atFirst.eq_dir ctx.oriented,straight,chosen] using
        (Finset.Subset.rfl : row true (OneOpen.arm j) ∩ M ⊆ _)
    · change x ∈ (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g last
      have back := (congrArg ((Y.word (C.word (zone sel) ctx.oriented xs last)).palette g) finish).trans (right g keep)
      rw [back,←atLast.eq_dir ctx.oriented,straight,chosen]
      exact mem_inter.2 ⟨mem_row.2 (incident_true.2 near),permit⟩

end Seven.LegCut
