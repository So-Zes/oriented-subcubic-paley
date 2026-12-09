module

public import Draft.Core.SingleOpenEnd
public import Draft.Core.PairOpenEnds
public import Draft.Core.TwoOpenTransfer

@[expose] public section

/-! # Installing the four auxiliary colours selected by the B table -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset PathWord InducedClusters MoveFamily.Choices

theorem RunView.label_chain {G Q : ArcPin.ArcSet} {V A : Finset ℕ} {x y : ℕ} {m : LegMove}
    (F : RunView G Q V A x y m) (Y : ColourChange) (sg : Y.sign F.sense=true) (g : ℕ → Colour)
    (start : paley (g F.left) (g F.first)) (mid : paley (g F.first) (g F.last)) (out : paley (g F.last) (g F.right)) :
    QMap (chainLinks m) (Y.labels.symm ∘ g) := by
  apply F.frame.links
  all_goals apply Y.read_incident; rw [sg]
  exacts [incident_true.2 start,incident_true.2 mid,incident_true.2 out]

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "Port" => RunView G C.conditions V C.openVariables (v 0) (v sel.extent)

private theorem arm_after : ∀ (c : Colour) (j : OneOpen.Slot), paley c (c+OneOpen.arm j) := by decide +kernel

theorem two_run_placement [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {m n : LegMove} (F : Port m) (J : Port n)
    (fm : m ∈ C.openRuns) (jn : n ∈ C.openRuns) (sep : Disjoint m.arms n.arms) (cover : C.openVariables=m.arms∪n.arms)
    {xs : List ℕ} {last : ℕ} {e : TwoOpen.Family} (family : TwoOpen.isE e=false) (Y : ColourChange) (f : ℕ → Colour)
    (required : QMap C.conditions f) (forwardF : Y.sign F.sense=true) (forwardJ : Y.sign J.sense=true)
    (leftF : Y.labels (f F.left)=0) (leftJ : Y.labels (f J.left)=TwoOpen.origin e)
    {body : List (ℕ × Bool)} {ls : List OneOpen.Letter} {t : Bool}
    (path : (Y.word (C.word (zone sel) ctx.oriented xs last)).path=(v 0,t)::body)
    (finish : last=v sel.extent) (legal : OneOpen.Legal false ls)
    (reads : ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      OneOpen.Reads ((Y.word (C.word (zone sel) ctx.oriented xs last)).palette g) t body ls) :
    (Y.word (C.word (zone sel) ctx.oriented xs last)).Success (Y.labels ∘ f) := by
  have fm₁ := (mem_filter.1 fm).1
  have fm₂ := (mem_filter.1 fm).2.1
  have jn₁ := (mem_filter.1 jn).1
  have jn₂ := (mem_filter.1 jn).2.1
  have onF {z : ℕ} (h : z ∈ m.arms) : z ∈ C.openVariables := cover.symm ▸ mem_union_left _ h
  have onJ {z : ℕ} (h : z ∈ n.arms) : z ∈ C.openVariables := cover.symm ▸ mem_union_right _ h
  have originF := (Y.law F.sense (f F.right) (f F.left)).2 (required.sarc F.frame.shore)
  have originJ := (Y.law J.sense (f J.right) (f J.left)).2 (required.sarc J.frame.shore)
  change incident (Y.sign F.sense) _ _ at originF
  change incident (Y.sign J.sense) _ _ at originJ
  rw [forwardF,leftF,incident_true] at originF
  rw [forwardJ,leftJ,incident_true] at originJ
  apply TwoOpen.transfer family path legal originF originJ
  intro j x c₁ c₂ ac cr xc bc cs xc'
  obtain ⟨g,agree,la,ra,lb,rb⟩ := F.assignment J sep cover (Y.labels ∘ f) (OneOpen.arm (TwoOpen.first j)) c₁
    (TwoOpen.origin e+OneOpen.arm (TwoOpen.second j)) c₂
  have mapF := F.label_chain Y forwardF g (by
    rw [agree _ F.leftOut,Function.comp_apply,leftF,la]
    simpa only [zero_add] using arm_after 0 (TwoOpen.first j)) (by simpa only [la,ra] using ac)
    (by simpa only [ra,agree _ F.rightOut,Function.comp_apply] using cr)
  have mapJ := J.label_chain Y forwardJ g (by
    rw [agree _ J.leftOut,Function.comp_apply,leftJ,lb]
    exact arm_after _ _) (by simpa only [lb,rb] using bc)
    (by simpa only [rb,agree _ J.rightOut,Function.comp_apply] using cs)
  have links := C.run_links_map (zone sel) ctx.oriented (xs:=xs) (last:=last) (Y.labels.symm ∘ g) (fun a ha => by
    rcases mem_union.1 (cover ▸ ha) with one | two
    · exact ⟨m,fm₁,fm₂,one,(chain_maps m _).1 mapF⟩
    · exact ⟨n,jn₁,jn₂,two,(chain_maps n _).1 mapJ⟩)
  have size := extent_pos sel
  have bound := sel.extent_le
  have route := full_index sel ctx
  have back := (route.next (sel.extent-1) (by omega)).symm
  rw [show sel.extent-1+1=sel.extent by omega] at back
  obtain ⟨ff,_,_,ll⟩ := F.disjoint_names J sep
  have atFirst := pair_end_palette C (zone sel) ctx (xs:=xs) (last:=last) Y f (onF F.members.1) (onJ J.members.1)
    (entry_inside sel (i:=0) (Nat.zero_le _)) (entry_inside sel (i:=1) (by omega)) (route.next 0 (by omega))
    F.frame.left.nb.symm J.frame.left.nb.symm ff g agree
  have atLast := pair_end_palette C (zone sel) ctx (xs:=xs) (last:=last) Y f (onF F.members.2) (onJ J.members.2)
    (entry_inside sel le_rfl) (entry_inside sel (Nat.sub_le ..)) back F.frame.right.nb.symm J.frame.right.nb.symm ll g agree
  refine ⟨g,agree,Y.of_changed_links links,?_,reads g agree,?_⟩
  · rw [atFirst,←F.frame.left.eq_dir ctx.oriented,←J.frame.left.eq_dir ctx.oriented,forwardF,forwardJ,la,lb]
  · change x ∈ (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g last
    have eq := (congrArg ((Y.word (C.word (zone sel) ctx.oriented xs last)).palette g) finish).trans atLast
    rw [eq,←F.frame.right.eq_dir ctx.oriented,←J.frame.right.eq_dir ctx.oriented,Y.sign_not,Y.sign_not,
      forwardF,forwardJ,ra,rb]
    exact mem_inter.2 ⟨mem_row.2 (incident_false.2 xc),mem_row.2 (incident_false.2 xc')⟩

end Seven.LegCut
