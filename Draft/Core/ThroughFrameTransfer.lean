module

public import Draft.Core.ThroughFrameCheck
public import Draft.Core.FreshFiniteNames
public import Draft.Core.InducedTemplate

@[expose] public section

/-!
# Transport of a matched deletion frame to the original graph

Fresh extra slots complete the sixteen-name map used by a witness. Only
old retained edges, the original six-site patch, and its spokes are
needed to carry the witness back to the graph.
-/

namespace Seven.Through.Frame
open TwoSites PairTable

private theorem zipped (f : Fin 8 → Port) (l : List (Fin 8)) :
    l.zip (l.map f) = l.map (fun j => (j,f j)) := by
  induction l with
  | nil => rfl
  | cons a tail ih => simp [ih]

theorem named_frame {G : Finset (ℕ × ℕ)} (g : Fin 8 → ℕ) (v : Fin 6 → ℕ) (p : Port → ℕ)
    (ig : Function.Injective g) (iv : Function.Injective v) (apart : ∀ i j, g i ≠ v j)
    (l ms : List Edge) (f : Fin 8 → Port) (original : ∀ e ∈ MarkTable.old l ms, Nb G (g e.1) (g e.2))
    (interior : ∀ e ∈ inner, Nb G (v e.1) (v e.2)) (contact : ∀ j, Nb G (v (site j)) (p j))
    (chosen : ∀ i ∈ ends ms, p (f i) = g i) :
    ∃ z, TemplateCopy (frame l ms ((ends ms).map f)).toFinset G z := by
  let names := Fin.append g v
  have unique : Function.Injective names := Fin.append_injective_iff.2 ⟨ig,iv,apart⟩
  obtain ⟨extra,eInj,_,fresh⟩ := fresh_finite_names (fun _ : Fin 2 => 0) ∅ (range names) (by simp) (by simp)
  let z : Fin 16 → ℕ := Fin.append names extra
  have inj : Function.Injective z := Fin.append_injective_iff.2
    ⟨unique,eInj,fun i j e => fresh j (mem_range.2 ⟨i,e⟩)⟩
  have old_name (i : Fin 8) : z (oldVertex i) = g i := by
    change Fin.append names extra ((i.castAdd 6).castAdd 2) = g i
    rw [Fin.append_left]
    exact Fin.append_left g v i
  have new_name (i : Fin 6) : z (patchVertex i) = v i := by
    change Fin.append names extra ((Fin.natAdd 8 i).castAdd 2) = v i
    rw [Fin.append_left]
    exact Fin.append_right g v i
  refine ⟨z,inj,?_⟩
  intro e he
  have mem := List.mem_toFinset.1 he
  rcases List.mem_append.1 mem with before | links
  · rcases List.mem_append.1 before with old | path
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.1 old
      simpa only [Prod.map_fst,Prod.map_snd,old_name] using original a ha
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.1 path
      simpa only [Prod.map_fst,Prod.map_snd,new_name] using interior a ha
  · obtain ⟨⟨i,j⟩,hj,rfl⟩ := List.mem_map.1 links
    rw [zipped] at hj
    obtain ⟨k,hk,pair⟩ := List.mem_map.1 hj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    simpa only [old_name,new_name,chosen k hk] using (contact (f k)).symm

theorem no_frame {G : Finset (ℕ × ℕ)} {E : Finset (Vertex × Vertex)} {z : Vertex → ℕ}
    (copy : TemplateCopy E G z) (girth : Girth5 G) (sep : NoSharedPentagon G) :
    (¬ Girth5 E ∨ ¬ NoSharedPentagon E) → False := by
  rintro (short | fork)
  · exact short (MarkTable.girth_of_neighbours girth z copy.1.injOn (fun {_ _} h => copy.nb h))
  · exact fork (sep.pull z copy.1.injOn (fun {_ _} h => copy.nb h))

end Seven.Through.Frame
