module

public import Draft.Parts.Obst.SecondB
public import Draft.Parts.Obst.Classify
public import Draft.Parts.Obst.MilestoneA

@[expose] public section

/-!
# A chain inside a cubic graph without small cuts

Let B be oriented, cubic, with no nontrivial cut of fewer than three arcs, and let S = A ∪ P ⊆ B be a member of
the list of chain form. All vertices of S have degree three in S except the β vertices (degree two), at most
two of them. Hence S spans B (`Cub.spans`), and every arc of B outside S joins two β vertices (`chain_core`).
So B = S (no β vertex), or B is a necklace (two β vertices and the arc between them); one β vertex is
impossible. In both cases B has a map to `second` (`fn_glue`, `neck_map`).

`chain_cubic` proves `ChainCubic`, and `checkpointC_of_S` gives checkpoint C from Theorem S.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

theorem Cub.noloop {B : Finset (V × V)} (c : Cub B) {e : V × V} (he : e ∈ B) : e.1 ≠ e.2 := by
  intro k
  obtain ⟨a, b⟩ := e
  simp only at k
  subst k
  exact c.ori _ _ he he

theorem chain_core {B A P : Finset (V × V)} {x y : V} {wA wP : Option V} (c : Cub B)
    (LA : Low false A x y wA) (LP : Low true P x y wP) (d : supp A ∩ supp P = {x, y}) (sub : A ∪ P ⊆ B)
    (bA : ∀ z, wA = some z → deg A z = 2) (bP : ∀ z, wP = some z → deg P z = 2) :
    supp (A ∪ P) = supp B ∧ ∀ e ∈ B, e ∉ A ∪ P → ∀ v, (e.1 = v ∨ e.2 = v) → (wA = some v ∨ wP = some v) := by
  classical
  have disj := chain_disjoint LA LP d
  have full : ∀ v ∈ supp (A ∪ P), wA ≠ some v → wP ≠ some v → 3 ≤ deg (A ∪ P) v := by
    intro v hv h1 h2
    by_cases vx : v = x
    · subst vx
      rw [deg_union disj]
      have a1 := LA.left
      have a2 := LP.left
      rw [ite_eq_right (by decide)] at a1
      rw [ite_eq_left rfl] at a2
      omega
    by_cases vy : v = y
    · subst vy
      rw [deg_union disj]
      have a1 := LA.right
      have a2 := LP.right
      rw [ite_eq_right (by decide)] at a1
      rw [ite_eq_left rfl] at a2
      omega
    rw [supp_union, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact (LA.inner v hv vx vy h1).trans (deg_mono Finset.subset_union_left v)
    · exact (LP.inner v hv vx vy h2).trans (deg_mono Finset.subset_union_right v)
  have extra : ∀ e ∈ B, e ∉ A ∪ P → ∀ v, (e.1 = v ∨ e.2 = v) → v ∈ supp (A ∪ P) →
      (wA = some v ∨ wP = some v) := by
    intro e he hS v hv vs
    by_contra k
    push Not at k
    exact full_vertex c sub he hS hv (full v vs k.1 k.2)
  let T : Finset V := wA.toFinset ∪ wP.toFinset
  have memT : ∀ v, v ∈ T ↔ (wA = some v ∨ wP = some v) := by
    intro v; simp [T, Option.mem_def]
  have o1 : wA.toFinset.card ≤ 1 := by cases wA <;> simp
  have o2 : wP.toFinset.card ≤ 1 := by cases wP <;> simp
  have cT : T.card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
  have low : ∀ v ∈ supp (A ∪ P), 3 ≤ deg (A ∪ P) v + (if v ∈ T then 1 else 0) := by
    intro v hv
    by_cases h : v ∈ T
    · rw [ite_eq_left h]
      rcases (memT v).1 h with h | h
      · have := bA v h
        have := deg_mono (A := A) (B := A ∪ P) Finset.subset_union_left v
        omega
      · have := bP v h
        have := deg_mono (A := P) (B := A ∪ P) Finset.subset_union_right v
        omega
    · rw [ite_eq_right h]
      rw [memT] at h
      push Not at h
      exact (full v hv h.1 h.2).trans (by omega)
  have sl := sum_lower (S := A ∪ P) T low
  have ne : (A ∪ P).Nonempty := by
    obtain ⟨w, hw⟩ := mem_supp.1 LA.mem_left
    rcases hw with hw | hw
    · exact ⟨_, Finset.mem_union_left _ hw⟩
    · exact ⟨_, Finset.mem_union_left _ hw⟩
  have sp := c.spans sub ne (by omega)
  refine ⟨sp, fun e he hS v hv => extra e he hS v hv ?_⟩
  rw [sp]
  rcases hv with rfl | rfl
  · exact fst_mem_supp he
  · exact snd_mem_supp he

/-- the β vertex of a chain is not in the other chain -/
theorem FB.not_other {z : V} {k : Bool} {A P : Finset (V × V)} {x y : V} (h : FB z k A x y)
    (d : supp A ∩ supp P = {x, y}) : z ∉ supp P := by
  intro k'
  have : z ∈ supp A ∩ supp P := Finset.mem_inter.2 ⟨h.mid_mem, k'⟩
  rw [d, Finset.mem_insert, Finset.mem_singleton] at this
  obtain ⟨n1, n2, -⟩ := h.mid
  rcases this with e | e
  · exact n1 e
  · exact n2 e

theorem cub_chain {B A P : Finset (V × V)} {x y : V} (c : Cub B) (hA : Forces false A x y)
    (hP : Forces true P x y) (d : supp A ∩ supp P = {x, y}) (sub : A ∪ P ⊆ B) :
    ∃ f : V → Fin 7, SMap B f := by
  classical
  have d' : supp P ∩ supp A = {x, y} := by rw [Finset.inter_comm]; exact d
  rcases forces_cases hA with hA' | ⟨z, hA'⟩ <;> rcases forces_cases hP with hP' | ⟨z', hP'⟩
  · -- no β vertex: B = A ∪ P
    obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d sub (fun _ h => by cases h) (fun _ h => by cases h)
    have eq : B ⊆ A ∪ P := by
      intro e he
      by_contra hS
      rcases ex e he hS e.1 (Or.inl rfl) with h | h <;> cases h
    obtain ⟨f, hf⟩ := fn_glue hA' hP' d
    exact ⟨f, hf.mono eq⟩
  · -- one β vertex in the chain with equal labels
    exfalso
    obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d sub (fun _ h => by cases h)
      (fun _ h => by cases h; exact hP'.deg_mid)
    have disj := chain_disjoint hA'.low hP'.low d
    have dz : deg (A ∪ P) z' = 2 := by
      rw [deg_union disj, hP'.deg_mid, deg_eq_zero.2 (hP'.not_other d')]
    have zB : z' ∈ supp B := supp_mono sub (supp_mono Finset.subset_union_right hP'.mid_mem)
    obtain ⟨e, he, hS, hz⟩ := deg_lt_exists sub (v := z') (by rw [dz, c.cubic z' zB]; omega)
    have k1 := ex e he hS e.1 (Or.inl rfl)
    have k2 := ex e he hS e.2 (Or.inr rfl)
    simp only [Option.some.injEq, reduceCtorEq, false_or] at k1 k2
    exact c.noloop he (k1.symm.trans k2)
  · -- one β vertex in the chain with different labels
    exfalso
    obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d sub (fun _ h => by cases h; exact hA'.deg_mid)
      (fun _ h => by cases h)
    have disj := chain_disjoint hA'.low hP'.low d
    have dz : deg (A ∪ P) z = 2 := by
      rw [deg_union disj, hA'.deg_mid, deg_eq_zero.2 (hA'.not_other d)]
    have zB : z ∈ supp B := supp_mono sub (supp_mono Finset.subset_union_left hA'.mid_mem)
    obtain ⟨e, he, hS, hz⟩ := deg_lt_exists sub (v := z) (by rw [dz, c.cubic z zB]; omega)
    have k1 := ex e he hS e.1 (Or.inl rfl)
    have k2 := ex e he hS e.2 (Or.inr rfl)
    simp only [Option.some.injEq, reduceCtorEq, or_false] at k1 k2
    exact c.noloop he (k1.symm.trans k2)
  · -- two β vertices: a necklace
    obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d sub (fun _ h => by cases h; exact hA'.deg_mid)
      (fun _ h => by cases h; exact hP'.deg_mid)
    have ends : ∀ e ∈ B, e ∉ A ∪ P → (e = (z, z') ∨ e = (z', z)) := by
      intro e he hS
      have k1 := ex e he hS e.1 (Or.inl rfl)
      have k2 := ex e he hS e.2 (Or.inr rfl)
      simp only [Option.some.injEq] at k1 k2
      have nl := c.noloop he
      obtain ⟨a, b⟩ := e
      simp only at k1 k2 nl
      rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
      · exact absurd rfl nl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl nl
    have disj := chain_disjoint hA'.low hP'.low d
    have dz : deg (A ∪ P) z = 2 := by
      rw [deg_union disj, hA'.deg_mid, deg_eq_zero.2 (hA'.not_other d)]
    have zB : z ∈ supp B := supp_mono sub (supp_mono Finset.subset_union_left hA'.mid_mem)
    obtain ⟨e, he, hS, -⟩ := deg_lt_exists sub (v := z) (by rw [dz, c.cubic z zB]; omega)
    have glue : ∀ (u w : V), (u, w) ∈ B → (∀ e ∈ B, e ∉ A ∪ P → e = (u, w)) →
        (∃ f : V → Fin 7, SMap (A ∪ P) f ∧ second (f u) (f w)) → ∃ f : V → Fin 7, SMap B f := by
      intro u w _ only ⟨f, hf, hs⟩
      refine ⟨f, fun e' he' => ?_⟩
      by_cases h : e' ∈ A ∪ P
      · exact hf e' h
      · rw [only e' he' h]; exact hs
    rcases ends e he hS with rfl | rfl
    · refine glue z z' he (fun e' he' h' => ?_) ?_
      · rcases ends e' he' h' with rfl | rfl
        · rfl
        · exact absurd he (c.ori _ _ he')
      · obtain ⟨f, hf, hs⟩ := neck_map hA' hP' d true
        exact ⟨f, hf, by simpa using hs⟩
    · refine glue z' z he (fun e' he' h' => ?_) ?_
      · rcases ends e' he' h' with rfl | rfl
        · exact absurd he (c.ori _ _ he')
        · rfl
      · obtain ⟨f, hf, hs⟩ := neck_map hA' hP' d false
        exact ⟨f, hf, by simpa using hs⟩

theorem chain_cubic : ChainCubic := by
  intro n D asym cubic three A B x y hA hB d sub
  have c : Cub (arcsRel D) :=
    { ori := oriented_arcsRel.2 asym
      cubic := cubic_arcsRel asym cubic
      three := fun X hX hn hne => three_arcsRel cubic three X (Finset.ssubset_iff_subset_ne.2 ⟨hX, hne⟩) hn }
  obtain ⟨f, hf⟩ := cub_chain c hA hB d sub
  exact ⟨f, fun u v h => hf (u, v) (mem_arcsRel'.2 h)⟩

/-- checkpoint C from Theorem S -/
theorem checkpointC_of_S (S : Stmt.ObstructionTheorem) : Stmt.CheckpointC := checkpointC_of S chain_cubic

end Seven.Obst
