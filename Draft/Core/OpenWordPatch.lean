module

public import Draft.Core.NoOpenPatch
public import Draft.Core.TreePins
public import Draft.Core.GateCases

@[expose] public section

/-!
# The graph interface of Proposition 12.1

A word records the remaining run or D-arm labels as variables. The finite
word theorem refers only to the path bonds, lists, and incidences on these
variables and exterior labels. A graph extraction identifies those records
with the original edges and recovers an extension preserving the exterior.
-/

namespace Seven.PathWord

open Finset

inductive WordContact where
  | marked (q r : ℕ) (toward : Bool)
  | fixed (arm : ℕ) (toward : Bool)
deriving DecidableEq

def WordContact.labels (f : ℕ → Colour) : WordContact → Colours
  | .marked q r s => mark (f q) (f r) s
  | .fixed a s => row s (f a)

/-- A vertex name in an open arm can be reassigned. All other exterior
names retain their given labels. The links include the middle arcs of runs
and each open arm's fixed exterior contact. -/
structure OpenWord where
  path : List (ℕ × Bool)
  last : ℕ
  openArms : Finset ℕ
  links : Finset (ℕ × ℕ)
  required : Finset (ℕ × ℕ)
  contacts : Finset (ℕ × WordContact)

namespace OpenWord

def vertices (W : OpenWord) := (W.path.map Prod.fst ++ [W.last]).toFinset

/-- The word predicate involves no ambient graph. It is the statement
checked for the start, internal and closing states of the §12 families. -/
def Certificate (W : OpenWord) : Prop :=
  ∀ f : ℕ → Colour, QMap W.required f →
    ∃ a k : ℕ → Colour, (∀ i, i ∉ W.openArms → a i = f i) ∧
      QMap W.links a ∧ QMap (bonds W.last W.path) k ∧
      ∀ entry ∈ W.contacts, k entry.1 ∈ entry.2.labels a

end OpenWord

/-- The combinatorial translation of a reduced graph to its word. All
fields here are incidence, membership, or separation facts. -/
structure OpenPatch (G H : Finset (ℕ × ℕ)) (arms : Finset ℕ) (W : OpenWord) where
  marked : MarkedArms G H W.vertices arms
  unchanged : Disjoint (supp H) W.openArms
  links_out : Disjoint (supp W.links) W.vertices
  required : W.required ⊆ H
  mark_at : ∀ a ∈ arms, (marked.owner a, WordContact.marked
    (marked.family.left a) (marked.family.right a) (dir G a (marked.owner a))) ∈ W.contacts
  fixed_at : ∀ v b s, (v, WordContact.fixed b s) ∈ W.contacts → v ∈ W.vertices ∧ b ∉ W.vertices
  cover : ∀ e ∈ del G arms, e ∈ H ∨ e ∈ W.links ∨ e ∈ bonds W.last W.path ∨
    ∃ v b s, (v, WordContact.fixed b s) ∈ W.contacts ∧ e = ArcPin.leg b v s

/-- Transfer the pure word's certificate to the stated map of H″. -/
theorem OpenPatch.extend {G H : Finset (ℕ × ℕ)} {arms : Finset ℕ} {W : OpenWord}
    (P : OpenPatch G H arms W) (o : Oriented G) (word : W.Certificate)
    {f : ℕ → Colour} (hf : QMap H f) : ∃ g, QMap G g ∧ ∀ v ∈ supp H, g v = f v := by
  obtain ⟨a,k,same,links,path,fit⟩ := word f (hf.mono P.required)
  have kept (v) (hv : v ∈ supp H) : a v = f v := same v (disjoint_left.1 P.unchanged hv)
  let paint := MarkedArms.onSites W.vertices a k
  have outer : QMap H paint := by
    apply hf.congr
    intro v hv
    have out : v ∉ W.vertices := fun h => disjoint_left.1 P.marked.exterior hv (mem_union_left _ h)
    simpa [paint, MarkedArms.onSites, out] using kept v hv
  have reach : QMap W.links paint := links.congr
    fun v hv => by simp [paint, MarkedArms.onSites, disjoint_left.1 P.links_out hv]
  have bonds_ok : QMap (bonds W.last W.path) paint := by
    apply path.congr
    intro v hv
    have present : v ∈ W.vertices := bond_support W.last W.path hv
    simp [paint, MarkedArms.onSites, present]
  have skeleton : QMap (del G arms) paint := by
    intro e he
    rcases P.cover e he with old | stem | edge | ⟨v,b,s,hc,rfl⟩
    · exact outer _ old
    · exact reach _ stem
    · exact bonds_ok _ edge
    · have contact : incident s (a b) (k v) := mem_row.1 (fit _ hc)
      obtain ⟨inside,out⟩ := P.fixed_at v b s hc
      cases s <;> simpa [paint, MarkedArms.onSites, inside, out, ArcPin.leg] using contact
  obtain ⟨g,hg,stays⟩ := P.marked.restore o a k skeleton (fun v hv => fit _ (P.mark_at v hv))
  exact ⟨g,hg,fun v hv => (stays v hv).trans (kept v hv)⟩

end Seven.PathWord

namespace Seven.PathReduction

open PathWord

def WordCases {G : ArcPin.ArcSet} {m : ℕ} (P : PathReduction G m) : Prop :=
  ∀ ps, P.Admissible ps →
    (∃ (arms : Finset ℕ) (t : ClosedTrace arms), Nonempty (ClosedPatch G (ArcPin.expandAll ps P.H) arms t)) ∨
    (∃ (arms : Finset ℕ) (W : OpenWord), Nonempty (OpenPatch G (ArcPin.expandAll ps P.H) arms W) ∧
      W.Certificate)

/-- Assemble the graph-facing X1 input of the long-tree proof from a §11
word extraction. Closed words use W; words with open arms use only the
corresponding finite word certificate. -/
theorem wordExtension_of_extraction {G : ArcPin.ArcSet} {m : ℕ} (P : PathReduction G m)
    (o : Oriented G) (extract : P.WordCases) : P.WordExtension := by
  intro ps legal f hf
  rcases extract ps legal with ⟨_,_,⟨model⟩⟩ | ⟨_,_,⟨model⟩,cert⟩
  · exact model.extend o hf
  · exact model.extend o cert hf

/-- The §15 conclusion for an extracted path. Both remaining local inputs
are the word and gate certificates together with their graph placements. -/
theorem contradicts_failure_of_cases {G : ArcPin.ArcSet} {m n : ℕ} (P : PathReduction G m)
    (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (noMap : Stmt.ObstructionNoMap)
    (close : RecloseBeta) (inner : ObstructionTipSquare) (ends : ShortAfterErase)
    (girth : Girth5 G) (words : P.WordCases) (gates : P.GateCases) : False :=
  P.contradicts_failure h s noMap close (P.gateBounds_of_cases h s inner ends girth gates)
    (P.wordExtension_of_extraction h.graph.oriented words)

end Seven.PathReduction
