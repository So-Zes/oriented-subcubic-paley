module

public import Draft.Core.SpanningArms
public import Draft.Core.RunSitePositions

@[expose] public section

/-! # Naming a spanning run in the order of the active path

The physical middle arc can point in either direction. Reading the run
backwards switches all four signs and exchanges the two exterior vertices.
-/

namespace Seven.LegCut

open Finset PathWord

def chainLinks (m : LegMove) : ArcPin.ArcSet := {(m.left,m.first),(m.first,m.last),(m.last,m.right)}

theorem chain_maps (m : LegMove) (f : ℕ → Colour) : QMap (chainLinks m) f ↔
    paley (f m.left) (f m.first) ∧ paley (f m.first) (f m.last) ∧ paley (f m.last) (f m.right) := by
  constructor
  · intro h
    exact ⟨h (m.left,m.first) (by simp [chainLinks]),h (m.first,m.last) (by simp [chainLinks]),
      h (m.last,m.right) (by simp [chainLinks])⟩
  · rintro ⟨a,b,c⟩ e he
    simp only [chainLinks,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [a,b,c]

structure SpanFrame (G L Q : ArcPin.ArcSet) (V A : Finset ℕ) (x y a b q r : ℕ) (s : Bool) : Prop where
  opened : A={a,b}
  apart : a≠b
  left : SArc G s a x
  right : SArc G (!s) b y
  outside₁ : q ∉ A
  outside₂ : r ∉ A
  shore : SArc Q s r q
  owners : ∀ z ∈ V, ∀ t ∈ A, Nb G t z → (t=a ∧ z=x) ∨ (t=b ∧ z=y)
  links : ∀ g : ℕ → Colour, incident s (g q) (g a) → incident s (g a) (g b) → incident s (g b) (g r) → QMap L g

theorem SpanFrame.reversed {G L Q : ArcPin.ArcSet} {V A : Finset ℕ} {x y a b q r : ℕ} {s : Bool}
    (F : SpanFrame G L Q V A x y a b q r s) : SpanFrame G L Q V A y x b a r q (!s) := by
  refine ⟨F.opened.trans (Finset.pair_comm ..),F.apart.symm,F.right,by simpa only [Bool.not_not] using F.left,
    F.outside₂,F.outside₁,F.shore.symm,fun z hz t ht edge => (F.owners z hz t ht edge).symm,?_⟩
  intro g p h t
  exact F.links g (incident_not.1 t) (incident_not.1 h) (incident_not.1 p)

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

include ctx d clean in
theorem indexed_run_ports {m : LegMove} (open' : m ∈ C.openRuns) {i j : ℕ}
    (order : (pos sel m.firstSite=i ∧ pos sel m.lastSite=j) ∨ (pos sel m.firstSite=j ∧ pos sel m.lastSite=i)) :
    ∃ a b q r s, SpanFrame G (chainLinks m) C.conditions V m.arms (v i) (v j) a b q r s ∧
      q ∉ C.openVariables ∧ r ∉ C.openVariables := by
  obtain ⟨member,pair,mode⟩ := mem_filter.1 open'
  have valid := T.family.valid _ member
  obtain ⟨run,_,_⟩ := valid.shape.resolve_left (fun bad => pair bad.1)
  obtain ⟨au,vb⟩ := run.site_directions clean
  have key := run.only_sites clean ctx.oriented d ctx.tree
  have offLeft : m.left ∉ C.openVariables := fun h => valid.leftOut (mem_union_right _ (mem_sdiff.1 h).1)
  have offRight : m.right ∉ C.openVariables := fun h => valid.rightOut (mem_union_right _ (mem_sdiff.1 h).1)
  have frame : SpanFrame G (chainLinks m) C.conditions V m.arms
      m.firstSite m.lastSite m.first m.last m.left m.right true := by
    refine ⟨rfl,pair,sarc_true.2 au,sarc_false.2 vb,?_,?_,sarc_true.2 (C.unconverted_shore member mode),?_,?_⟩
    · exact fun h => valid.leftOut (valid.removed h)
    · exact fun h => valid.rightOut (valid.removed h)
    · intro z hz t ht near
      have h : t=m.first ∨ t=m.last := by simpa only [LegMove.arms,mem_insert,mem_singleton] using ht
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl,key.1 _ ((zone sel).sites hz) near⟩
      · exact Or.inr ⟨rfl,key.2 _ ((zone sel).sites hz) near⟩
    · intro g qa ab br'
      exact (chain_maps m g).2 ⟨incident_true.1 qa,incident_true.1 ab,incident_true.1 br'⟩
  obtain ⟨_,fst,lst⟩ := T.names _ member
  have leftAt := (pos_spec sel ((mem_sites sel _).1 fst).1).2
  have rightAt := (pos_spec sel ((mem_sites sel _).1 lst).1).2
  rcases order with ⟨lo,hi⟩ | ⟨hi,lo⟩
  · rw [lo] at leftAt
    rw [hi] at rightAt
    exact ⟨_,_,_,_,_,leftAt.symm ▸ rightAt.symm ▸ frame,offLeft,offRight⟩
  · rw [hi] at leftAt
    rw [lo] at rightAt
    exact ⟨_,_,_,_,_,leftAt.symm ▸ rightAt.symm ▸ frame.reversed,offRight,offLeft⟩

include ctx d clean in
theorem span_run_ports {m : LegMove} (open' : m ∈ C.openRuns) (span : Spans sel m) :
    ∃ a b q r s, SpanFrame G (chainLinks m) C.conditions V m.arms (v 0) (v sel.extent) a b q r s ∧
      q ∉ C.openVariables ∧ r ∉ C.openVariables :=
  indexed_run_ports T ctx d clean C open' span

include d clean in
theorem spanning_frame {m : LegMove} (open' : m ∈ C.openRuns) (span : Spans sel m) (only : C.openVariables=m.arms)
    (xs : List ℕ) (last : ℕ) :
    ∃ a b q r s, SpanFrame G (C.word (zone sel) ctx.oriented xs last).links C.conditions V C.openVariables
      (v 0) (v sel.extent) a b q r s := by
  obtain ⟨a,b,q,r,s,F,qOff,rOff⟩ := span_run_ports T ctx d clean C open' span
  obtain ⟨hm,pair,_⟩ := mem_filter.1 open'
  refine ⟨a,b,q,r,s,only.trans F.opened,F.apart,F.left,F.right,qOff,rOff,F.shore,
    fun z hz t ht nb => F.owners z hz t (only ▸ ht) nb,?_⟩
  intro g qa ab br'
  have fits := (chain_maps m g).1 (F.links g qa ab br')
  apply C.run_links_map (zone sel) ctx.oriented g
  exact fun _ hx => ⟨m,hm,pair,only ▸ hx,fits⟩

end Seven.LegCut

/-! # Physical names and exterior shores of two disjoint runs -/

namespace Seven.LegCut

open Finset PathWord

structure RunView (G Q : ArcPin.ArcSet) (V opened : Finset ℕ) (x y : ℕ) (m : LegMove) where
  first : ℕ
  last : ℕ
  left : ℕ
  right : ℕ
  sense : Bool
  frame : SpanFrame G (chainLinks m) Q V m.arms x y first last left right sense
  leftOut : left ∉ opened
  rightOut : right ∉ opened

namespace RunView

variable {G Q : ArcPin.ArcSet} {V A : Finset ℕ} {x y : ℕ} {m n : LegMove}
variable (F : RunView G Q V A x y m) (J : RunView G Q V A x y n)

theorem members : F.first ∈ m.arms ∧ F.last ∈ m.arms := by rw [F.frame.opened]; simp

theorem disjoint_names (sep : Disjoint m.arms n.arms) :
    F.first≠J.first ∧ F.first≠J.last ∧ F.last≠J.first ∧ F.last≠J.last := by
  have dis {z w : ℕ} (one : z ∈ m.arms) (two : w ∈ n.arms) : z≠w :=
    fun eq => disjoint_left.1 sep one (eq.symm ▸ two)
  exact ⟨dis F.members.1 J.members.1,dis F.members.1 J.members.2,
    dis F.members.2 J.members.1,dis F.members.2 J.members.2⟩

theorem assignment (sep : Disjoint m.arms n.arms) (cover : A=m.arms∪n.arms) (f : ℕ → Colour)
    (a b c d : Colour) : ∃ g : ℕ → Colour, (∀ z, z ∉ A → g z=f z) ∧
      g F.first=a ∧ g F.last=b ∧ g J.first=c ∧ g J.last=d := by
  let g (z : ℕ) := if z=F.first then a else if z=F.last then b else if z=J.first then c else if z=J.last then d else f z
  obtain ⟨ac,ad,bc,bd⟩ := F.disjoint_names J sep
  have ab := F.frame.apart
  have cd := J.frame.apart
  refine ⟨g,?_,by simp [g],by simp [g,ab.symm],by simp [g,ac.symm,bc.symm],by simp [g,ad.symm,bd.symm,cd.symm]⟩
  intro z hz
  have no (w : ℕ) (hw : w ∈ A) : z≠w := fun e => hz (e.symm ▸ hw)
  rw [cover] at hz no
  simp only [g,ite_eq_right (no _ (mem_union_left _ F.members.1)),ite_eq_right (no _ (mem_union_left _ F.members.2)),
    ite_eq_right (no _ (mem_union_right _ J.members.1)),ite_eq_right (no _ (mem_union_right _ J.members.2))]

end RunView

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

include ctx d clean in
theorem leaf_frame {m : LegMove} (run : m ∈ C.openRuns) (start : lowSite sel m=0) :
    Nonempty (RunView G C.conditions V C.openVariables (v 0) (v (highSite sel m)) m) := by
  have indices := site_order sel m
  rw [start] at indices
  obtain ⟨a,b,q,r,s,F,qOut,rOut⟩ := indexed_run_ports T ctx d clean C run indices
  exact ⟨⟨a,b,q,r,s,F,qOut,rOut⟩⟩

end Seven.LegCut
