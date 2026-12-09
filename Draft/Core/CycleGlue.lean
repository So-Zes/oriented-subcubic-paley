module

public import Draft.Core.WindowArms

@[expose] public section

/-!
# Gluing a coloured directed cycle to its exterior

Cyclic indexing lists each edge of the rim exactly once. The spokes may
have repeated exterior names, which are already assigned their colours
by the same exterior function.
-/

namespace Seven.CleanWindow

variable {k : ℕ} {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

theorem CycleChart.glue (q : CycleChart G K true k) (ori : Oriented G)
    {f : ℕ → Fin 7} (hf : QMap (del G K) f) (c : Site k → Fin 7)
    (along : ∀ i, paley (c i) (c (i+1))) (spoke : ∀ i, paley (f (q.o i)) (c i)) : Maps G := by
  let rim := (List.finRange (k+5)).map fun i : Site k => (i,i+1)
  let spokes := (List.finRange (k+5)).map fun i : Site k => (i,i)
  have adjacent (i : Site k) : (i,i+1) ∈ rim := List.mem_map.2 ⟨i,List.mem_finRange _,rfl⟩
  have patch : Patch G q.v q.o rim spokes := by
    refine ⟨q.inj,fun i j => (q.different i j).symm,?_⟩
    intro i w e
    rcases ((q.star i).nb _).1 e with eq | eq | eq
    · exact Or.inl ⟨_,eq,Or.inr (by simpa using adjacent (i-1))⟩
    · exact Or.inl ⟨_,eq,Or.inl (adjacent i)⟩
    · exact Or.inr ⟨_,eq,List.mem_map.2 ⟨i,List.mem_finRange _,rfl⟩⟩
  have sites : range q.v = K := Finset.ext fun i => mem_range.trans (q.listed i).symm
  apply patch.maps_dir ori hf (by rw [sites]) c
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 he
    rw [← (q.along i).eq_dir ori]
    exact along i
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 he
    rw [← (q.spoke i).eq_dir ori]
    exact spoke i

end Seven.CleanWindow
