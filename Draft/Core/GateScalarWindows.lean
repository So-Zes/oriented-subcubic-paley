module

public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Windows for the located addresses of the scalar receipts

The same windows as `Transfer.window`, for `Scalars.located`: different windows
certify a long list of addresses in separate declarations, so the kernel never
keeps all reductions of one long list in one term. -/

namespace Seven.GateSheet.Scalars

def locatedWindow (src dst : List Nat) (addresses : Array Nat) (start count : Nat) : Bool :=
  let s := src.toArray
  let d := dst.toArray
  (List.range count).all fun k =>
    let i := start+k
    decide (d[addresses[i]!]? = some s[i]!)

theorem locatedWindow_join {src dst : List Nat} {addresses : Array Nat} {start n m : Nat}
    (left : locatedWindow src dst addresses start n = true)
    (right : locatedWindow src dst addresses (start+n) m = true) :
    locatedWindow src dst addresses start (n+m) = true := by
  unfold locatedWindow at left right ⊢
  rw [List.range_add,List.all_append,Bool.and_eq_true_iff]
  refine ⟨left,?_⟩
  simpa only [List.all_map,Function.comp_def,Nat.add_assoc] using right

theorem located_of_windows {src dst : List Nat} {addresses : Array Nat}
    (whole : locatedWindow src dst addresses 0 src.length = true) :
    located src dst addresses = true := by
  simpa only [locatedWindow,located,Nat.zero_add] using whole

end Seven.GateSheet.Scalars
