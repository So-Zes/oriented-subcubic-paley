module

public import Draft.Parts.Kernel.Split

@[expose] public section

/-!
# The three-sum of two cubes: part 0

The orientations in which the edges 0, 1 have the directions (0: backward, 1: backward) have a map to the tournament.
Bit slicing over the 2^19 remaining orientations at once.
-/
namespace Seven.Tables.U_CubeCube_0
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(0, 2), (0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (7, 9), (7, 11), (8, 9), (8, 12), (9, 13), (10, 11), (10, 12), (11, 13), (12, 13), (0, 7), (1, 8), (3, 10)]

/-- the check, over an abstract algebra -/
def prog {α : Type} (A : Alg α) : α :=
  (A.ex fun v2 => (A.when (mem 66 v2) (A.and (A.when (arcN v2 0) (A.dig 0 1)) (A.ex fun v8 => (A.ex fun v10 => (A.and (A.ex fun v5 => (A.and (A.ex fun v1 => (A.and (edge A v1 v2 2) (A.and (edge A v1 v5 3) (edge A v1 v8 19)))) (A.ex fun v4 => (A.and (A.when (arcN v4 0) (A.dig 0 1)) (A.and (A.ex fun v3 => (A.and (edge A v3 v4 5) (A.and (edge A v3 v5 6) (edge A v3 v10 20)))) (A.ex fun v6 => (A.and (edge A v2 v6 4) (A.and (edge A v4 v6 7) (edge A v5 v6 8))))))))) (A.ex fun v13 => (A.and (A.ex fun v7 => (A.and (edge A 0 v7 18) (A.and (A.ex fun v9 => (A.and (edge A v7 v9 9) (A.and (edge A v8 v9 11) (edge A v9 v13 13)))) (A.ex fun v11 => (A.and (edge A v7 v11 10) (A.and (edge A v10 v11 14) (edge A v11 v13 16))))))) (A.ex fun v12 => (A.and (edge A v8 v12 12) (A.and (edge A v10 v12 15) (edge A v12 v13 17))))))))))))

set_option maxRecDepth 100000 in
theorem ok : Nat.beq (prog (num (List.replicate 2 1 ++ List.replicate 19 2))) (ones (List.replicate 2 1 ++ List.replicate 19 2)) = true := by decide +kernel

theorem rel (o : Nat → Bool) : Rel (List.replicate 2 1 ++ List.replicate 19 2) (fixD 2 o) (prog (num (List.replicate 2 1 ++ List.replicate 19 2))) (prog (sem (fixD 2 o))) := by
  unfold prog
  slice_rel (ok_fix 2 19 o)

theorem holds (o : Nat → Bool) : prog (sem (fixD 2 o)) := use ok (ok_fix 2 19 o) (rel o)

theorem part (o : Nat → Bool) (h0' : o 0 = false) (h1' : o 1 = false) : ∃ f : Nat → Nat, (∀ v, f v < 7) ∧ Resp E o f := by
  obtain ⟨v2, h2, _, ⟨e0, _⟩, ⟨v8, h8, ⟨v10, h10, ⟨v5, h5, ⟨v1, h1, e2, e3, e19⟩, ⟨v4, h4, ⟨e1, _⟩, ⟨v3, h3, e5, e6, e20⟩, ⟨v6, h6, e4, e7, e8⟩⟩⟩, ⟨v13, h13, ⟨v7, h7, e18, ⟨v9, h9, e9, e11, e13⟩, ⟨v11, h11, e10, e14, e16⟩⟩, ⟨v12, h12, e12, e15, e17⟩⟩⟩⟩⟩ := holds o
  exact ⟨fun v => [0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13].getD v 0, getD_bound (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]), fit_false (p := 0) h0' e0, fit_false (p := 1) h1' e1, fit_of (p := 2) (by decide) e2, fit_of (p := 3) (by decide) e3, fit_of (p := 4) (by decide) e4, fit_of (p := 5) (by decide) e5, fit_of (p := 6) (by decide) e6, fit_of (p := 7) (by decide) e7, fit_of (p := 8) (by decide) e8, fit_of (p := 9) (by decide) e9, fit_of (p := 10) (by decide) e10, fit_of (p := 11) (by decide) e11, fit_of (p := 12) (by decide) e12, fit_of (p := 13) (by decide) e13, fit_of (p := 14) (by decide) e14, fit_of (p := 15) (by decide) e15, fit_of (p := 16) (by decide) e16, fit_of (p := 17) (by decide) e17, fit_of (p := 18) (by decide) e18, fit_of (p := 19) (by decide) e19, fit_of (p := 20) (by decide) e20, trivial⟩

end Seven.Tables.U_CubeCube_0
