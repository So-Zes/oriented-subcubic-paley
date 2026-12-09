module

public import Draft.Core.EndGateCompute
public import Draft.Core.EndGateBankRules

@[expose] public section

/-!
# Numbering the tight cases and the twelve views of their boundaries

The first three views are the pair relation and its two projections.
The other nine give the triple relation and the projections through a
direct or marked seam in either orientation.
-/

namespace Seven.EndGate.Compute

structure Diagram where
  long : Bool
  back : Bool
  code : ℕ
  deriving DecidableEq, Inhabited

def unpack (d : ℕ) : Width := fun i => ⟨d / 3^i.val % 3, Nat.mod_lt _ (by decide)⟩

def modeOf (v : Fin 12) : Mode :=
  if v.val<3 then .plain else if v.val=3 then .triple else .sew ((v.val-4).testBit 1) ((v.val-4).testBit 0)

def passOf (v : Fin 12) : Option Bool :=
  if v.val=0 ∨ v.val=3 then none else if v.val<3 then some (v.val==2) else some ((v.val-4).testBit 2)

def bankId (v : Fin 12) : Fin 4 := if v.val=0 then 0 else if v.val<3 then 1 else if v.val=3 then 2 else 3

def limit (v : Fin 12) : ℕ := #[12,41,73,287][(bankId v).val]!

def valid (d : Diagram) (v : Fin 12) : Bool := d.long || v.val<3

def Cell (bank : Fin 4 → Array ℕ) (d : Diagram) (v : Fin 12) : Prop :=
  valid d v = true → ∃ ids : List ℕ, rowCheck (modeOf v) d.long d.back (passOf v) (unpack d.code)
    (limit v) (Bank.select (bank (bankId v)) ids) = true

def pairView : Option Bool → Fin 12
  | none => 0
  | some false => 1
  | some true => 2

def sewView (mark forward dir : Bool) : Fin 12 := ⟨4+4*dir.toNat+2*mark.toNat+forward.toNat,
  by cases mark <;> cases forward <;> cases dir <;> decide⟩

theorem pair_views : ∀ p : Option Bool, modeOf (pairView p) = .plain ∧ passOf (pairView p) = p ∧
    bankId (pairView p) = (if p.isSome then 1 else 0) ∧ limit (pairView p) = (if p.isSome then 41 else 12) := by
  intro p
  cases p with
  | none => decide +kernel
  | some d => cases d <;> decide +kernel

theorem sew_views : ∀ m f d : Bool, modeOf (sewView m f d) = .sew m f ∧
    passOf (sewView m f d) = some d ∧ bankId (sewView m f d) = 3 ∧ limit (sewView m f d) = 287 := by
  decide +kernel

end Seven.EndGate.Compute
