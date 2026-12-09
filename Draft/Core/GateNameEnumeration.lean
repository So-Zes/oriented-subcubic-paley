module

public import Draft.Core.GateRequestBits
public import Draft.Core.GateRepresentatives

@[expose] public section

/-!
# Completeness of the finite search through exterior name classes

A representative first appears at its own slot. If a bad colour tuple
is compatible with the actual names, its actual class vector follows
one of the branches enumerated for this tuple.
-/

namespace Seven.GateBits

open GateTable

def classPrefix (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f

private theorem prefix_at {f : ℕ → ℕ} {n i : ℕ} (h : i < n) : (classPrefix f n)[i]?=some (f i) := by
  rw [List.getElem?_eq_getElem (by simpa [classPrefix] using h)]
  simp [classPrefix]

private theorem prefix_absent {f : ℕ → ℕ} {n i : ℕ} (h : n ≤ i) : (classPrefix f n)[i]?=none :=
  List.getElem?_eq_none (by simpa [classPrefix] using h)

private theorem accepted_prefix {val f : ℕ → ℕ} {bans : List Pair} {n k : ℕ} (hk : k < n)
    (lower : f k ≤ k) (fixed : f (f k)=f k) (colour : val (f k)=val k)
    (apart : ∀ e ∈ bans, e.1 < n → e.2 < n → f e.1≠f e.2) :
    accepted val bans k (f k) (classPrefix f k)=true := by
  simp only [accepted,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨⟨?_,colour⟩,List.all_eq_true.2 ?_⟩
  · by_cases same : f k=k
    · exact Or.inl same
    · exact Or.inr (by rw [prefix_at (by omega : f k < k),fixed])
  · intro e he
    by_cases endAt : e.2=k
    · rw [endAt]
      by_cases before : e.1 < k
      · have diff : f e.1≠f k := endAt ▸ apart e he (by omega) (endAt.symm ▸ hk)
        simp [prefix_at before,diff]
      · simp [prefix_absent (Nat.le_of_not_gt before)]
    · simp [endAt]

theorem partition_present {val f : ℕ → ℕ} {bans : List Pair} {n : ℕ}
    (lower : ∀ i < n, f i ≤ i) (fixed : ∀ i < n, f (f i)=f i) (colour : ∀ i < n, val (f i)=val i)
    (apart : ∀ e ∈ bans, e.1 < n → e.2 < n → f e.1≠f e.2) :
    classPrefix f n ∈ partitions val bans n := by
  have step (k : ℕ) (bound : k ≤ n) : classPrefix f k ∈ partitions val bans k := by
    induction k with
    | zero => simp [classPrefix,partitions]
    | succ k ih =>
      have hk : k < n := by omega
      apply List.mem_flatMap.2
      refine ⟨classPrefix f k,ih (by omega),List.mem_map.2 ⟨f k,List.mem_filter.2 ⟨List.mem_range.2 (by have := lower k hk; omega),
        accepted_prefix hk (lower k hk) (fixed k hk) (colour k hk) apart⟩,?_⟩⟩
      simp [classPrefix,List.range_succ]
  exact step n le_rfl

/-- A checked matching exists for the actual names. It excludes every
exceptional tuple compatible with those same names. -/
theorem matching_from_table {n bits bound : ℕ} {value : ℕ → ℕ → ℕ} {bad : List ℕ} {bans : List Pair}
    {rows : List (ℕ × List Pair)} {f : ℕ → ℕ} {w : ℕ}
    (table : matchingTable n bits bound value bad bans rows=true) (member : w ∈ bad)
    (lower : ∀ i < n, f i ≤ i) (fixed : ∀ i < n, f (f i)=f i) (colour : ∀ i < n, value w (f i)=value w i)
    (apart : ∀ e ∈ bans, e.1 < n → e.2 < n → f e.1≠f e.2) :
    ∃ qs, cleanPairs bound (classPrefix f n) qs=true ∧
      ∀ t ∈ bad, compatible (classPrefix f n) (value t)=true → denied qs (value t)=true := by
  have localRows := List.all_eq_true.1 table w member
  have row := List.all_eq_true.1 localRows _ (partition_present lower fixed colour apart)
  cases existsRow : rows.lookup (number bits (classPrefix f n)) with
  | none => simp [existsRow] at row
  | some qs =>
    simp only [existsRow,Bool.and_eq_true] at row
    refine ⟨qs,row.1,fun t ht good => ?_⟩
    simpa only [good,Bool.not_true,Bool.false_or] using List.all_eq_true.1 row.2 t ht

end Seven.GateBits
