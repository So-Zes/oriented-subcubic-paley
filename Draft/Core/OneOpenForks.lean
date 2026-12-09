module

public import Draft.Core.OneOpenForkCheck
public import Draft.Core.OpenRowRules
public import Draft.Core.OneOpenForks0
public import Draft.Core.OneOpenForks1
public import Draft.Core.OneOpenForks2
public import Draft.Core.OneOpenForks3
public import Draft.Core.OneOpenForks4
public import Draft.Core.OneOpenForks5
public import Draft.Core.OneOpenForks6
public import Draft.Core.OneOpenForks7

@[expose] public section

/-!
# Gluing one-open word fronts on both sides of a retained branch

At a shared arm the two physical auxiliary colours agree. For a spanning
run the right start is seen through the reflection about its terminal
colour r. Every colour at the off-route neighbour admits a common label
for the branch site.
-/

namespace Seven.OneOpen

open CleanWindow

private theorem all_forks (i : Index) (k : ForkKind) (y : Colour) : forkCheck i k y = true := by
  let r : Fin 100 := ⟨i.val%100,Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨i.val/100,by omega⟩
  have same : blockIndex b.val r = i := by
    apply Fin.ext
    change (100*(i.val/100)+i.val%100)%791 = i.val
    omega
  suffices branches : ∀ g : Fin 8, forkCheck (blockIndex g.val r) k y = true by
    simpa only [same] using branches b
  intro g
  fin_cases g
  exacts [forks0 r k y,forks1 r k y,forks2 r k y,forks3 r k y,
    forks4 r k y,forks5 r k y,forks6 r k y,forks7 r k y]

private theorem glue {t : Bool} {U V : Front} (k : ForkKind) (left : CoveredAt record t false U)
    (right : CoveredAt record (other k t) false V) (y : Colour) :
    ∃ x a b, incident t y x ∧ x ∈ U a ∧ linked k a b = true ∧ coord k x ∈ V b := by
  obtain ⟨i,typeI,flagI,rowI⟩ := left
  obtain ⟨j,typeJ,flagJ,rowJ⟩ := right
  have no {w : ℕ} (flag : previous w = true → false = true) : previous w = false :=
    Bool.eq_false_iff.2 fun yes => Bool.false_ne_true (flag yes)
  have matchType : side (record j) = other k (side (record i)) := by simpa only [typeI] using typeJ
  obtain ⟨x,a,b,site,atA,link,atB⟩ := fork_sound (all_forks i k y) (no flagI) matchType (no flagJ)
  exact ⟨x,a,b,typeI ▸ site,rowI a x atA,link,rowJ b _ atB⟩

/-- A6, already transported to the actual labels of the two fronts. -/
theorem shared_fork {t : Bool} {U V : Front} (left : CoveredAt record t false U) (right : CoveredAt record t false V)
    (y : Colour) : ∃ x a, incident t y x ∧ x ∈ U a ∧ x ∈ V a := by
  have k : target 0 = none := rfl
  obtain ⟨x,a,b,site,atA,link,atB⟩ := glue 0 left (by simpa [other,k] using right) y
  have eq : a=b := by simpa [linked,k] using link
  exact ⟨x,a,site,atA,by simpa [coord,k,eq] using atB⟩

private theorem target_cases : ∀ r : Colour, bit (neighbourhood false 0) r = true → ∃ k, target k = some r := by
  decide +kernel

/-- A5, with the right front expressed in the colours before reversal. -/
theorem run_fork {t : Bool} {U V : Front} (left : CoveredAt record t false U) (right : CoveredAt record (!t) false V)
    (r y : Colour) (endArc : paley r 0) :
    ∃ x a b, incident t y x ∧ x ∈ U a ∧ paley (arm a) (r-arm b) ∧ r-x ∈ V b := by
  obtain ⟨k,form⟩ := target_cases r (bit_neighbourhood.2 (incident_false.2 endArc))
  obtain ⟨x,a,b,site,atA,link,atB⟩ := glue k left (by simpa [other,form] using right) y
  exact ⟨x,a,b,site,atA,by simpa [linked,form] using link,by simpa [coord,form] using atB⟩

end Seven.OneOpen
