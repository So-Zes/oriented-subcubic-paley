module

public import Draft.Core.OppositeTemplate
public import Draft.Core.OppositeColours

@[expose] public section

/-!
# Gluing the path and the directed cycle to an exterior map

The indexed description allows the path length and its third neighbours
to vary. Exterior vertices may repeat whenever the requested relations
permit it.
-/

namespace Seven.OppositeMarks

open AlternatingPath CleanWindow

structure Layout (m : Mode) (k : Kind) (G : Arcs) where
  d : ℕ
  site : ℕ → ℕ
  port : ℕ → ℕ
  rim : ℕ → ℕ
  boundary : Axis → ℕ
  long : 2 ≤ d
  finalSign : direction k d = m.endOut
  distinct : ∀ i ≤ d, ∀ j ≤ d, site i = site j → i = j
  offPath : ∀ i ≤ d, ∀ j ≤ d, port i ≠ site j
  rimDistinct : ∀ i < m.length, ∀ j < m.length, rim i = rim j → i = j
  rimOffPath : ∀ i ≤ d, site i ∉ rimSet m rim ∧ port i ∉ rimSet m rim
  boundaryOff : ∀ i, boundary i ∉ rimSet m rim ∧ boundary i ∉ sites site d
  cover : G ⊆ del G (rimSet m rim ∪ sites site d) ∪ wires k site port d ∪
    ringArcs m.pentagon rim ∪ contactArcs m rim (site 0) (site d) boundary

def Layout.address {m k G} (L : Layout m k G) (f : ℕ → Colour) : Boundary :=
  addr (f (L.boundary .q)) (f (L.boundary .r)) (f (L.boundary .z)) (f (L.boundary .h))

theorem Layout.address_coord {m k G} (L : Layout m k G) (f : ℕ → Colour) (i : Axis) :
    coord (L.address f) i = f (L.boundary i) := by
  have h := coords (f (L.boundary .q)) (f (L.boundary .r)) (f (L.boundary .z)) (f (L.boundary .h))
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- The requested map on the exterior extends over the actual original arc set. -/
theorem Layout.maps {m k G} (L : Layout m k G) (types : Admissible m k) {f : ℕ → Colour}
    (shore : QMap (del G (rimSet m L.rim ∪ sites L.site L.d)) f)
    (zero : f (L.port 0) = 0) (ask : Request m (f (L.port L.d)) (L.address f)) : Maps G := by
  classical
  have frame := frame_of_index k L.site L.port L.d L.distinct L.offPath
  obtain ⟨R,reached,draw⟩ := frame.drawing zero L.long
  rw [L.finalSign] at reached
  obtain ⟨x,y,path,a,c⟩ := path_colours types reached ask
  obtain ⟨g,hg,first,last,fixed⟩ := draw x y path
  let name := fun i : Fin m.length => L.rim i.val
  have injective : Function.Injective name := fun i j eq => Fin.ext (L.rimDistinct _ i.isLt _ j.isLt eq)
  let h := Function.extend name (fun i => a i.val) g
  have known (i : ℕ) (hi : i < m.length) : h (L.rim i) = a i :=
    injective.extend_apply (fun j => a j.val) g ⟨i,hi⟩
  have old {i : ℕ} (hi : i ∉ rimSet m L.rim) : h i = g i :=
    Function.extend_apply' _ _ _ (fun ⟨j,eq⟩ => hi (mem_rimSet.2 ⟨j.val,j.isLt,eq⟩))
  have oldWire {v : ℕ} (hv : v ∈ supp (wires k L.site L.port L.d)) : v ∉ rimSet m L.rim := by
    obtain ⟨i,hi,e | e⟩ := wires_support hv
    · exact e ▸ (L.rimOffPath i hi).1
    · exact e ▸ (L.rimOffPath i hi).2
  have rim := c.on_ring known
  have contact := c.on_contacts known ((old (L.rimOffPath 0 (by omega)).1).trans first)
    ((old (L.rimOffPath _ le_rfl).1).trans last) (fun i =>
      (old (L.boundaryOff i).1).trans ((fixed _ (L.boundaryOff i).2).trans (L.address_coord f i).symm))
  refine ⟨h,fun e he => ?_⟩
  rcases Finset.mem_union.1 (L.cover he) with rest | input
  · rcases Finset.mem_union.1 rest with left | localArc
    · rcases Finset.mem_union.1 left with prev | wire
      · obtain ⟨_,fst,snd⟩ := mem_del.1 prev
        have hf := Finset.notMem_union.1 fst
        have hs := Finset.notMem_union.1 snd
        rw [old hf.1,old hs.1,fixed _ hf.2,fixed _ hs.2]
        exact shore e prev
      · rw [old (oldWire (fst_mem_supp wire)),old (oldWire (snd_mem_supp wire))]
        exact hg e wire
    · exact rim e localArc
  · exact contact e input

end Seven.OppositeMarks
