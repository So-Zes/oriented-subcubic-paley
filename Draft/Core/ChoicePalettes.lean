module

public import Draft.Core.MoveWords
public import Draft.Core.StarPalettes
public import Draft.Core.ClosedFront

@[expose] public section

/-!
# Reading closed letters directly on the physical pinned reduction

The required arcs suffice to give every residual mark its five colours.
An isolated fixed contact gives three. Two residual marks at either
leaf admit at least three colours jointly, including parallel shore
arcs and converted runs incident to the leaf.
-/

namespace Seven.MoveFamily.Choices

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin}
    {xs : List ℕ} {last : ℕ}
    (C : T.family.Choices ps) (zone : ArmZone G K V A) (o : Oriented G)

local notation "M" => C.marked zone o
local notation "W" => C.word zone o xs last

theorem mark_condition {a : ℕ} (arm : a ∈ C.arms) : (M).family.edge a ∈ C.conditions := by
  obtain ⟨m,hm,hit⟩ := C.marked_shore zone o arm
  exact mem_biUnion.2 ⟨m,hm,hit⟩

theorem mark_five {f : ℕ → Colour} (required : QMap C.conditions f) {a : ℕ} (arm : a ∈ C.arms) :
    ((M).palette f a).card=5 := mark_card _ (required _ (C.mark_condition zone o arm))

theorem open_unchanged {f g : ℕ → Colour} (same : ∀ z, z ∉ C.openVariables → g z=f z)
    {a : ℕ} (arm : a ∈ C.arms) : (M).palette g a=(M).palette f a := by
  exact (M).unchanged_palette (fun z hz => same z (fun var => disjoint_left.1 C.variables_free hz var)) arm

/-- Exact geometry of a leaf with two residual marked arms. -/
def MarkedLeaf (G : ArcPin.ArcSet) (V A : Finset ℕ) (v : ℕ) : Prop :=
  v ∈ V ∧ ∃ i a b, Star G v i a b ∧ i ∈ V ∧ a ∈ A ∧ b ∈ A

/-- Geometry of an interior site with one off-path neighbour. -/
def Interior (G : ArcPin.ArcSet) (V : Finset ℕ) (v a : ℕ) : Prop :=
  v ∈ V ∧ a ∉ V ∧ ∃ i j, Star G v i j a ∧ i ∈ V ∧ j ∈ V

theorem leaf_palette {f : ℕ → Colour} (required : QMap C.conditions f) {v : ℕ}
    (leaf : MarkedLeaf G V C.arms v) : 3≤((W).palette f v).card := by
  obtain ⟨site,i,a,b,star,path,first,second⟩ := leaf
  have out {c : ℕ} (hc : c ∈ C.arms) : c ∉ V := fun mem => disjoint_left.1 (M).apart mem hc
  change 3≤(((M).physicalWord _ _ _ _).palette _ _).card
  rw [(M).two_slots _ _ _ _ o f site star path (out first) (out second)]
  simp only [MarkedArms.contact,ite_eq_left first,ite_eq_left second]
  have count := inter_count ((M).palette f a) ((M).palette f b)
  rw [C.mark_five zone o required first,C.mark_five zone o required second] at count
  omega

theorem inner_palette {f : ℕ → Colour} {v a : ℕ} (here : Interior G V v a) :
    (W).palette f v=(M).contact f v a := by
  obtain ⟨site,outer,i,j,star,left,right⟩ := here
  exact (M).one_slot _ _ _ _ o f site star left right outer

/-- Each non-path neighbour of an interior vertex either belongs to the
residual marks or follows a marked vertex as an isolated fixed contact. -/
inductive ClosedBody (G : ArcPin.ArcSet) (V A : Finset ℕ) : Bool → List (ℕ × Bool) → Prop where
  | nil (previous : Bool) : ClosedBody G V A previous []
  | mark {previous v s a tail} (here : Interior G V v a) (marked : a ∈ A)
      (rest : ClosedBody G V A false tail) : ClosedBody G V A previous ((v,s)::tail)
  | fixed {v s a tail} (here : Interior G V v a) (kept : a ∉ A)
      (rest : ClosedBody G V A true tail) : ClosedBody G V A false ((v,s)::tail)

theorem body_letters {f : ℕ → Colour} (required : QMap C.conditions f) {previous : Bool} {body : List (ℕ × Bool)}
    (h : ClosedBody G V C.arms previous body) :
    ∃ final, OpenWord.ClosedLetters ((W).palette f) previous final body := by
  induction h with
  | nil p => exact ⟨p,.nil p⟩
  | mark here arm _ ih =>
    obtain ⟨final,tail⟩ := ih
    refine ⟨final,.mark ?_ tail⟩
    rw [C.inner_palette zone o here,MarkedArms.contact,ite_eq_left arm,C.mark_five zone o required arm]
  | fixed here kept _ ih =>
    obtain ⟨final,tail⟩ := ih
    refine ⟨final,.fixed ?_ tail⟩
    rw [C.inner_palette zone o here,MarkedArms.contact,ite_eq_right kept,row_card]

/-- The no-open case of the actual physical word, for both a path and a
fork whose retained branch neighbour is an isolated interior contact. -/
theorem closed_word {v : ℕ} {s : Bool} {body : List (ℕ × Bool)}
    (path : signedPath G last xs=(v,s)::body) (closed : C.openVariables=∅)
    (first : MarkedLeaf G V C.arms v) (finish : MarkedLeaf G V C.arms last)
    (letters : ClosedBody G V C.arms false body) : (W).FrontCertificate := by
  apply OpenWord.closed_certificate path
  · change MarkedArms.openLinks G V C.arms C.openVariables ⊆ C.conditions
    simp [MarkedArms.openLinks,closed]
  · intro f required
    exact ⟨C.leaf_palette zone o required first,C.leaf_palette zone o required finish,
      C.body_letters zone o required letters⟩

end Seven.MoveFamily.Choices
