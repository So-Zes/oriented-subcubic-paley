module

public import Draft.Core.GateMirrorRead
public import Draft.Core.GateStrategies

@[expose] public section

/-!
# Restoring the geometric requests of the referees' gate rows

For a concrete numbered stencil the two lists of rules and slot kinds
are small. Their equality identifies the data in the exported row.
A separate computation checks that every request in the plan has two
proper ports whose neighbours are adjacent in the actual skeleton.
-/

namespace Seven.GateTable.RefereeRows

abbrev Plan := List (Option (GateMirror.Port × GateMirror.Port))

def proper (ks : List Kind) : Port → Bool
  | .first j => decide (j < ks.length)
  | .last j => ks[j]? == some .run

theorem proper_sound {ks : List Kind} {p : Port} (h : proper ks p = true) : p.Proper ks := by
  cases p with
  | first j => exact (of_decide_eq_true h : j < ks.length)
  | last j => exact beq_iff_eq.1 h

/-- Check just the geometric condition on the selected pair of exterior ports. -/
def available (P : Stencil) : Option (GateMirror.Port × GateMirror.Port) → Bool
  | none => true
  | some (a,b) =>
    let u := (port a).neighbour P
    let v := (port b).neighbour P
    let A : Finset (Vertex ℕ × Vertex ℕ) := skeleton P.edges.toFinset P.state
    letI := Finset.decidableMem (u,v) A
    letI := Finset.decidableMem (v,u) A
    proper P.kinds (port a) && (proper P.kinds (port b) && decide ((u,v) ∈ A ∨ (v,u) ∈ A))

private theorem available_pair {P : Stencil} {a b : GateMirror.Port}
    (valid : available P (some (a,b)) = true) :
    (port a).Proper P.kinds ∧ (port b).Proper P.kinds ∧
    Nb (skeleton P.edges.toFinset P.state) ((port a).neighbour P) ((port b).neighbour P) := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.1 valid
  obtain ⟨last,edge⟩ := Bool.and_eq_true_iff.1 second
  exact ⟨proper_sound first,proper_sound last,of_decide_eq_true edge⟩

/-- The words verified in the numerical library cover the same normalized inputs. -/
theorem table {P : Stencil} {M : GateMirror.Stencil} {words bad : List ℕ}
    (kinds : P.kinds = M.kinds.map kind) (rules : P.rules = M.rules.map rule)
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions bad =
      Slice.ones (GateMirror.radices M.kinds)) :
    coverage (radices P.kinds) P.rules words ||| exceptions bad = Slice.ones (radices P.kinds) := by
  simpa only [kinds,rules,radices_eq,coverage_eq,exceptions_eq] using checked

/-- Substitute the published empty exception list before comparing the concrete bit masks. -/
theorem empty_coverage (M : GateMirror.Stencil) (words bad : List ℕ)
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions bad =
      Slice.ones (GateMirror.radices M.kinds)) (empty : bad = []) :
    GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions [] =
      Slice.ones (GateMirror.radices M.kinds) := by
  subst bad
  exact checked

/-- An empty list of exceptional tuples supplies an unconditional row for every sign. -/
theorem full_bank {P : Stencil} {M : GateMirror.Stencil} {words : List ℕ}
    (kinds : P.kinds = M.kinds.map kind) (rules : P.rules = M.rules.map rule)
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions [] =
      Slice.ones (GateMirror.radices M.kinds)) : P.RowBank :=
  ⟨words,[],table kinds rules checked,fun _ => .full rfl⟩

/-- The same unconditional table can be transported to an isomorphic stencil,
where the first physical port may carry a different name. -/
theorem full_and_cover {P : Stencil} {M : GateMirror.Stencil} {words : List ℕ}
    (kinds : P.kinds = M.kinds.map kind) (rules : P.rules = M.rules.map rule)
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions [] =
      Slice.ones (GateMirror.radices M.kinds)) : P.RowBank ∧ Covers P.kinds P.rules [] :=
  ⟨full_bank kinds rules checked, cover_of_table P.tagged (table kinds rules checked)⟩

/-- A plan entry may exclude a signed direction because it has no exceptional
tuple, or because the exterior assignment satisfies the allowed directed request. -/
theorem requested_bank {P : Stencil} {M : GateMirror.Stencil} {words bad : List ℕ} {plan : Plan}
    (kinds : P.kinds = M.kinds.map kind) (rules : P.rules = M.rules.map rule)
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions bad =
      Slice.ones (GateMirror.radices M.kinds))
    (requests : GateMirror.planCheck M.kinds bad plan = true)
    (geometry : plan.all (available P) = true) : P.RowBank := by
  refine ⟨words,bad,table kinds rules checked,?_⟩
  intro s
  have lengths := congrArg List.length kinds
  simp only [Stencil.kinds,List.length_map] at lengths
  have bound : s.val < 2^M.kinds.length := lengths ▸ s.isLt
  have checkedRequest := plan_at requests bound
  rw [←kinds] at checkedRequest
  have count : plan.length = 2^M.kinds.length := beq_iff_eq.1 (Bool.and_eq_true_iff.1 requests).1
  have inside : s.val < plan.length := count.symm ▸ bound
  have entry : plan.getD s.val none ∈ plan := by
    rw [List.getD_eq_getElem _ _ inside]
    exact List.getElem_mem ..
  have present := List.all_eq_true.1 geometry _ entry
  cases h : plan.getD s.val none with
  | none =>
    rw [h] at checkedRequest
    exact .full checkedRequest
  | some p =>
    obtain ⟨a,b⟩ := p
    rw [h] at checkedRequest present
    obtain ⟨pa,pb,near⟩ := available_pair present
    exact .short (port a) (port b) pa pb near checkedRequest

end Seven.GateTable.RefereeRows
