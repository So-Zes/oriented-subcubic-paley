module

public import Draft.Lemmas.L20g_VertexSplit

@[expose] public section

namespace Seven

variable {V : Type*} [DecidableEq V]

/-- A degree-two vertex r and its cubic neighbour x, with three distinct outside endpoints. -/
structure SplicePatch (G : SparseInstance V) where
  base : SparseInstance V
  r : V
  x : V
  y : V
  a : V
  b : V
  rx : Bool
  ry : Bool
  xa : Bool
  xb : Bool
  vertexSet : G.vertices = insert r (insert x base.vertices)
  freshR : r ∉ insert x base.vertices
  freshX : x ∉ base.vertices
  memY : y ∈ base.vertices
  memA : a ∈ base.vertices
  memB : b ∈ base.vertices
  neAB : a ≠ b
  neAY : a ≠ y
  neBY : b ≠ y
  permutation : G.arcs.Perm (vertexArc r (rx,x) :: vertexArc r (ry,y) ::
    vertexArc x (xa,a) :: vertexArc x (xb,b) :: base.arcs)

/-- A new edge with these endpoints consumes two units of deficit on any set containing both. -/
def pairSlack (H : SparseInstance V) (p q : V) : Prop :=
  ∀ s ⊆ H.vertices, p ∈ s → q ∈ s → 5 ≤ cutDeficit H.arcs s

/-- Put the two restored colours into a map of the three-port remainder. -/
theorem patch_restore {G : SparseInstance V} (P : SplicePatch G) (f : V → Fin 7)
    (hf : ∀ e ∈ P.base.arcs, paley (f e.1) (f e.2)) (cx cr : Fin 7)
    (ha : incident P.xa (f P.a) cx) (hb : incident P.xb (f P.b) cx)
    (hx : incident P.rx cx cr) (hy : incident P.ry (f P.y) cr) : G.Maps := by
  let F := Function.update (Function.update f P.x cx) P.r cr
  have xnr : P.x ≠ P.r := fun h => P.freshR (Finset.mem_insert.mpr (Or.inl h.symm))
  have old {v : V} (hv : v ∈ P.base.vertices) : F v = f v := by
    have hr : v ≠ P.r := fun he => P.freshR (Finset.mem_insert_of_mem (he ▸ hv))
    have hx' : v ≠ P.x := fun he => P.freshX (he ▸ hv)
    simp [F, hr, hx']
  have xr : F P.x = cx := by simp [F, xnr]
  have rr : F P.r = cr := by simp [F]
  have hit (v w : V) (s : Bool) (h : incident s (F w) (F v)) :
      paley (F (vertexArc v (s,w)).1) (F (vertexArc v (s,w)).2) := by
    cases s <;> exact h
  refine ⟨F, fun e he => ?_⟩
  have hs := P.permutation.mem_iff.mp he
  simp only [List.mem_cons] at hs
  rcases hs with rfl | rfl | rfl | rfl | rest
  · exact hit _ _ _ (by simpa only [xr,rr] using hx)
  · exact hit _ _ _ (by simpa only [old P.memY,rr] using hy)
  · exact hit _ _ _ (by simpa only [old P.memA,xr] using ha)
  · exact hit _ _ _ (by simpa only [old P.memB,xr] using hb)
  · obtain ⟨h₁,h₂⟩ := P.base.ends e rest
    simpa only [old h₁,old h₂] using hf e rest

end Seven
