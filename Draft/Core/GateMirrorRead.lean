module

public import Draft.Core.GateRequestIndex
public import Draft.Parts.Kernel.Rows

@[expose] public section

/-!
# Reading gate tables from the referees' numerical library

The library and the physical stencils use different inductive types for
the same three kinds of boundary slot. Convert rules before reading
their coverage, and retain both the order and the side of every port
in a requested pair. The zero slot carries the normalized first colour.
-/

namespace Seven.GateTable.RefereeRows

def kind : GateMirror.Kind → Kind
  | .tip => .tip
  | .mark => .mark
  | .run => .run

def rule : GateMirror.Rule → Rule
  | .direct x y => .direct x y
  | .port k x y j => .port (kind k) x y j

def port : GateMirror.Port → Port
  | .first j => .first j
  | .last j => .last j

theorem atPort_eq (k : GateMirror.Kind) (j : ℕ) (x y : Fin 7) :
    (kind k).atPort j x y = k.atPort j x y := by cases k <;> rfl

theorem column_eq (r : GateMirror.Rule) (rad : List ℕ) (c : ℕ → Fin 7) :
    (rule r).column rad c = r.column rad c := by
  cases r with
  | direct x y => rfl
  | port k x y j => exact congrArg (Slice.dig rad j) (atPort_eq k j (c x) (c y))

theorem row_eq (rad : List ℕ) (w : ℕ) (rs : List GateMirror.Rule) :
    row rad w (rs.map rule) = GateMirror.row rad w rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg₂ Nat.land (column_eq r rad (colour w)) ih

theorem coverage_eq (rad : List ℕ) (rs : List GateMirror.Rule) (ws : List ℕ) :
    coverage rad (rs.map rule) ws = GateMirror.coverage rad rs ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [coverage,GateMirror.coverage,row_eq,ih]

theorem exceptions_eq (bad : List ℕ) : exceptions bad = GateMirror.exceptions bad := by
  induction bad with
  | nil => rfl
  | cons a as ih => simp only [exceptions,GateMirror.exceptions,ih]

theorem base_eq (j : ℕ) (k : GateMirror.Kind) : (kind k).base j = k.base j := by cases k <;> rfl

theorem radices_eq (ks : List GateMirror.Kind) : radices (ks.map kind) = GateMirror.radices ks := by
  apply List.ext_getElem (by simp [radices,GateMirror.radices])
  intro i _ _
  simp [radices,GateMirror.radices,base_eq]

theorem fetch_eq : ∀ (rad : List ℕ) (i j : ℕ), fetch rad i j = GateMirror.fetch rad i j
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: bs, i, j+1 => fetch_eq bs (i % Slice.size bs) j

private theorem run_eq (ks : List GateMirror.Kind) (j : ℕ) :
    (ks.map kind)[j]? = some Kind.run ↔ ks[j]? = some GateMirror.Kind.run := by
  rw [List.getElem?_map]
  cases ks[j]? with
  | none => simp
  | some k => cases k <;> simp [kind]

private theorem run_bit (ks : List GateMirror.Kind) (j : ℕ) :
    ((ks.map kind)[j]? == some Kind.run) = (ks[j]? == some GateMirror.Kind.run) := by
  rw [List.getElem?_map]
  cases ks[j]? with
  | none => rfl
  | some k => cases k <;> rfl

theorem read_eq (ks : List GateMirror.Kind) (i : ℕ) (p : GateMirror.Port) :
    (port p).read (ks.map kind) i = p.read ks i := by
  cases p <;> simp only [port,Port.read,GateMirror.Port.read,radices_eq,fetch_eq,run_eq]

theorem signature_eq (ks : List GateMirror.Kind) (s i : ℕ) :
    signatureFits (ks.map kind) s i = GateMirror.signatureFits ks s i := by
  simp only [signatureFits,GateMirror.signatureFits,List.length_map,run_bit,radices_eq,fetch_eq,
    readSign,GateMirror.readSign]

theorem short_eq (ks : List GateMirror.Kind) (bad : List ℕ) (s : ℕ) (a b : GateMirror.Port) :
    shortCheck (ks.map kind) bad s (port a) (port b) = GateMirror.shortCheck ks bad s a b := by
  simp only [shortCheck,GateMirror.shortCheck,signature_eq,read_eq]

/-- Local colour test for one entry of the referees' request list. -/
def requestCheck (ks : List Kind) (bad : List ℕ) (s : ℕ) :
    Option (GateMirror.Port × GateMirror.Port) → Bool
  | none => bad.all fun i => !signatureFits ks s i
  | some (a,b) => shortCheck ks bad s (port a) (port b)

theorem plan_at {ks : List GateMirror.Kind} {bad : List ℕ} {plan : List (Option (GateMirror.Port × GateMirror.Port))}
    (checked : GateMirror.planCheck ks bad plan = true) {s : ℕ} (bound : s < 2^ks.length) :
    requestCheck (ks.map kind) bad s (plan.getD s none) = true := by
  obtain ⟨length,rows⟩ := Bool.and_eq_true_iff.1 checked
  have inside : s < plan.length := (beq_iff_eq.1 length).symm ▸ bound
  have seen := List.all_eq_true.1 rows s (List.mem_range.2 inside)
  cases h : plan.getD s none with
  | none => simpa only [h,requestCheck,signature_eq] using seen
  | some p =>
    obtain ⟨a,b⟩ := p
    simpa only [h,requestCheck,short_eq] using seen

end Seven.GateTable.RefereeRows
