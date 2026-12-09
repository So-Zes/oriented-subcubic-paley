module

public import Draft.Lemmas.L18_CutDeficit
public import Draft.Lemmas.L02_Paley

@[expose] public section

namespace Seven

/-- Each appearance of a vertex as the tail or the head uses one incidence. -/
def arcDegree {V : Type*} [DecidableEq V] (edges : List (V × V)) (v : V) : ℕ :=
  (edges.countP fun e => decide (e.1 = v)) + (edges.countP fun e => decide (e.2 = v))

/-- A finite subcubic orientation satisfying the sparsity inequality on every vertex set. -/
structure SparseInstance (V : Type*) [DecidableEq V] where
  vertices : Finset V
  arcs : List (V × V)
  ends : ∀ e ∈ arcs, e.1 ∈ vertices ∧ e.2 ∈ vertices
  degree_le : ∀ v, arcDegree arcs v ≤ 3
  sparse : sparseOn arcs vertices

def SparseInstance.Maps {V : Type*} [DecidableEq V] (G : SparseInstance V) : Prop :=
  ∃ f : V → Fin 7, ∀ e ∈ G.arcs, paley (f e.1) (f e.2)

def SparseInstance.SmallerMaps {V : Type*} [DecidableEq V] (G : SparseInstance V) : Prop :=
  ∀ H : SparseInstance V, H.vertices ⊂ G.vertices → H.Maps

section Cut

variable {V : Type*} [DecidableEq V]

def crossingEdges (es : List (V × V)) (s : Finset V) :=
  es.filter fun e => decide ((e.1 ∈ s ∧ e.2 ∉ s) ∨ (e.1 ∉ s ∧ e.2 ∈ s))

def outerPort (s : Finset V) (e : V × V) : V := if e.1 ∈ s then e.2 else e.1

def innerPort (s : Finset V) (e : V × V) : V := if e.1 ∈ s then e.1 else e.2

/-- Drop an internal arc and attach each crossing to the representative in the chosen direction. -/
def contractArc (s : Finset V) (z : V) (direction : V × V → Bool) (e : V × V) :
    Option (V × V) :=
  if e.1 ∈ s ∧ e.2 ∈ s then none
  else if e.1 ∈ s ∨ e.2 ∈ s then
    if direction e then some (outerPort s e, z) else some (z, outerPort s e)
  else some e

end Cut

/-- The sparsity bound on a singleton excludes a loop. -/
theorem sparse_no_loop {V : Type*} [DecidableEq V] (G : SparseInstance V) (v : V) :
    (v, v) ∉ G.arcs := by
  intro h
  have hv := (G.ends (v, v) h).1
  have hs := G.sparse {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hp : 0 < insideCount G.arcs {v} :=
    List.countP_pos_iff.mpr ⟨(v, v), h, by simp⟩
  simp [cutDeficit] at hs
  omega

end Seven
