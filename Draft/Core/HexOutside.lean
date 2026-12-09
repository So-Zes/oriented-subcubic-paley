module

public import Draft.Core.HexSites

@[expose] public section

/-!
# The surviving contacts of a six-cycle

Each of the six third neighbours lies outside the ring. The contacts of
consecutive ring sites are distinct and nonadjacent. The contacts of
opposite ends q and r cannot coincide, since then two pentagons share
both of the edges to that common contact.
-/

namespace Seven.OppositeRuns

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {v p : Fin 6 → ℕ}

private theorem offsets : ∀ i : Fin 6, (i+1)+1 = i+2 ∧ (i+2)+1 = i+3 ∧ (i+4)+1 = i+5 ∧
    (i+5)+1 = i ∧ i ≠ i+2 ∧ i+1 ≠ i+3 := by decide +kernel

private theorem offsets_cover : ∀ i j : Fin 6, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 ∨ j = i+5 := by
  decide +kernel

theorem port_off_ring (H : OppositeRuns G K v p) (girth : Girth5 G) (i j : Fin 6) : p i ≠ v j := by
  obtain ⟨one,two,four,five,ne₁,ne₂⟩ := offsets i
  have a := Nb.of_mem (H.forward i)
  have b := Nb.of_mem (H.forward (i+1))
  rw [one] at b
  have c := Nb.of_mem (H.forward (i+2))
  rw [two] at c
  have e := Nb.of_mem (H.forward (i+4))
  rw [four] at e
  have f := Nb.of_mem (H.forward (i+5))
  rw [five] at f
  have st := H.star i
  rcases offsets_cover i j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (girth.nb_ne st.nb₃).symm
  · exact st.bc.symm
  · exact fun eq => girth.three _ _ _ a b (eq ▸ st.nb₃)
  · exact fun eq => girth.four _ _ _ _ (H.injective.ne ne₁) (H.injective.ne ne₂) a b c (eq ▸ st.nb₃.symm)
  · exact fun eq => girth.three _ _ _ f.symm e.symm (eq ▸ st.nb₃)
  · exact st.ac.symm

theorem consecutive (H : OppositeRuns G K v p) (girth : Girth5 G) (i : Fin 6) :
    p i ≠ p (i+1) ∧ ¬ Nb G (p i) (p (i+1)) :=
  girth.consecutive_ports (Nb.of_mem (H.forward i)) (H.star i).nb₃ (H.star (i+1)).nb₃
    (H.port_off_ring girth _ _).symm (H.port_off_ring girth _ _).symm

theorem outer_apart (H : OppositeRuns G K v p) (girth : Girth5 G) (sep : NoSharedPentagon G) : p 0 ≠ p 3 := by
  intro same
  have remote := H.port_off_ring girth (0 : Fin 6)
  have unique {a b c d : Fin 6} (nd : [a,b,c,d].Nodup) : [v a,v b,v c,v d,p 0].Nodup := by
    change (([a,b,c,d].map v) ++ [p 0]).Nodup
    refine List.nodup_append'.2 ⟨nd.map H.injective,by simp,?_⟩
    intro w member other
    obtain ⟨j,_,eq⟩ := List.mem_map.1 member
    exact remote j ((List.mem_singleton.1 other).symm.trans eq.symm)
  have last : Nb G (v 3) (p 0) := same.symm ▸ (H.star 3).nb₃
  have first : PentPath G (v 0) (v 1) (v 2) (v 3) (p 0) := ⟨unique (by decide),
    Nb.of_mem (H.forward 0),Nb.of_mem (H.forward 1),Nb.of_mem (H.forward 2),last⟩
  have second : PentPath G (v 0) (v 5) (v 4) (v 3) (p 0) := ⟨unique (by decide),
    Nb.of_mem' (H.forward 5),Nb.of_mem' (H.forward 4),Nb.of_mem' (H.forward 3),last⟩
  exact H.injective.ne (by decide : (1 : Fin 6) ≠ 5) (sep _ _ _ _ _ _ _ _ (H.star 0).nb₃ first second).1

end Seven.OppositeRuns
