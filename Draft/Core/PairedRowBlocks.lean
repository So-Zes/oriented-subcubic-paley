module

public import Draft.Core.PairedLaneSteps
public import Draft.Core.PairedTerminalMasks

@[expose] public section

/-! # Reading 32-row blocks of the paired-front certificate -/

namespace Seven.TwoOpen.CheckedRows

private def limit (g : Family) (w : ℕ) :=
  if isE g then 7 else if TwoOpen.previous w then 21 else 28

private def letter (n : ℕ) : Fin 28 := ⟨n%28,Nat.mod_lt _ (by decide)⟩

private theorem skipped {g : Family} {w target : ℕ} {l : Fin 28}
    (absent : ¬ l.val < limit g w) : stepTest g w target l = true := by
  by_cases e : isE g = true
  · rw [limit,ite_eq_left e] at absent
    rw [stepTest,ite_eq_left e,decide_eq_true (Nat.le_of_not_gt absent),Bool.true_or]
  · rw [limit,ite_eq_right e] at absent
    rw [stepTest,ite_eq_right e]
    by_cases flag : TwoOpen.previous w = true
    · rw [ite_eq_left flag] at absent
      rw [flag,OneOpen.pinned,decide_eq_true (Nat.le_of_not_gt absent),Bool.true_and,Bool.true_or]
    · rw [ite_eq_right flag] at absent
      exact (absent l.isLt).elim

private def endings (g : Family) (w : ℕ) : Bool :=
  if isE g then TwoOpen.side w || (List.finRange 3).all fun z => EndTests.test g w (pair 0 z)
  else (List.finRange 9).all fun p => EndTests.test g w p

private theorem read_endings {g : Family} {w : ℕ} (ok : endings g w = true) (p : Pair) :
    terminal g w p := by
  by_cases e : isE g = true
  · rw [endings,ite_eq_left e] at ok
    rcases Bool.or_eq_true_iff.1 ok with flag | covered
    · simp [terminal,e,flag]
    · have seen := EndTests.read_test (List.all_eq_true.1 covered (second p) (List.mem_finRange _))
      have same : second (pair 0 (second p))=second p := by
        apply Fin.ext
        change (3*0+(p.val%3))%3 = p.val%3
        omega
      simpa only [terminal,ite_eq_left e,same] using seen
  · rw [endings,ite_eq_right e] at ok
    exact EndTests.read_test (List.all_eq_true.1 ok p (List.mem_finRange _))

def row (g : Family) (entries : Array ℕ) (i : Index g) (hints : ℕ × ℕ) : Bool :=
  let w := record entries i
  ((List.range (limit g w)).all fun n => Lanes.step g w (record entries (witness g hints.1 n)) (letter n)) &&
    endings g w && (isE g || TwoOpen.side w ||
      (List.finRange 6).all fun k => closed g w k (OneOpen.packedIndex hints.2 k.val))

private theorem read_row {g : Family} {entries : Array ℕ} {i : Index g} {hints : ℕ × ℕ}
    (ok : row g entries i hints = true) : RowCheck g entries i hints.1 hints.2 := by
  obtain ⟨both,closing⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨steps,ends⟩ := Bool.and_eq_true_iff.1 both
  refine ⟨?_,read_endings ends,?_⟩
  · intro l
    by_cases h : l.val < limit g (record entries i)
    · have same : letter l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
      have checked := List.all_eq_true.1 steps l.val (List.mem_range.2 h)
      rw [same] at checked
      exact Lanes.read_step checked
    · exact skipped h
  · intro k
    rcases Bool.or_eq_true_iff.1 closing with free | checks
    · unfold closed
      rw [free,Bool.true_or]
    · exact List.all_eq_true.1 checks k (List.mem_finRange _)

def block (g : Family) (entries : Array ℕ) (hints : Array (ℕ × ℕ)) (b : ℕ) (group : Fin 7) : Bool :=
  (List.range 32).all fun offset =>
    let n := 32*group.val+offset
    row g entries (index g (224*b+n)) (rowAnswers g hints n)

theorem read_block {g : Family} {entries : Array ℕ} {hints : Array (ℕ × ℕ)} {b : ℕ}
    (checked : ∀ group, block g entries hints b group = true) (i : Fin 224) :
    ∃ u v, RowCheck g entries (index g (224*b+i.val)) u v := by
  let group : Fin 7 := ⟨i.val/32,by omega⟩
  have seen := List.all_eq_true.1 (checked group) (i.val%32) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  have eq : 32*group.val+i.val%32=i.val := by
    change 32*(i.val/32)+i.val%32=i.val
    omega
  change row g entries (index g (224*b+(32*group.val+i.val%32))) (rowAnswers g hints (32*group.val+i.val%32)) = true at seen
  rw [eq] at seen
  exact ⟨_,_,read_row seen⟩

end Seven.TwoOpen.CheckedRows
