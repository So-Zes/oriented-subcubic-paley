module

public import Draft.Core.GateSymmetryRecord

@[expose] public section

/-! # Numerical receipts for renumbered gates and restoration of a directed tip -/

namespace Seven.GateSheet.Transfer

def digit (j : Nat) (k : GateMirror.Kind) (s : Bool) (x y : Fin 7) : Nat :=
  if j = 0 then (if k = .run then y.val else s.toNat)
  else if k = .run then 7*x.val+y.val else x.val+7*s.toNat

def reversedDigit (first : Bool) (k : GateMirror.Kind) (v : Nat) : Nat :=
  let neg (a : Nat) := (-(Fin.ofNat 7 a)).val
  if first then 1-v
  else if k = .run then 7*neg (v%7)+neg (v/7) else 7*(1-v/7)+neg (v%7)

def reversedWord (ks : List GateMirror.Kind) (w : Nat) : Nat :=
  let rad := GateMirror.radices ks
  Slice.enc rad fun j => reversedDigit (decide (j=0)) (ks.getD j .mark) (GateMirror.fetch rad w j)

def reindex (ports : List Nat) (src dst : List GateMirror.Kind) (w : Nat) : Nat :=
  let slot (j : Nat) := ports.getD j 0
  let first (j : Nat) := Fin.ofNat 7 ((GateMirror.Port.first (slot j)).read src w)
  let last (j : Nat) := Fin.ofNat 7 ((GateMirror.Port.last (slot j)).read src w)
  let sense (j : Nat) := GateMirror.readSign (slot j) (GateMirror.fetch (GateMirror.radices src) w (slot j))
  Slice.enc (GateMirror.radices dst) fun j =>
    digit j (dst.getD j .mark) (sense j) (first j-first 0) (last j-first 0)

def respects (n : Names) (src dst : List GateMirror.Kind) : Bool :=
  decide (0 < dst.length) && (List.range dst.length).all fun j =>
    let k := n.ports.getD j 0
    decide (k < src.length ∧ (src[k]? = some .run ↔ dst[j]? = some .run) ∧ n.fromPorts.getD k 0 = j)

structure Tip where
  previous : Nat
  removed : Nat
  next : Nat
  slot : Nat

def Tip.misses (t : Tip) : GateMirror.Rule → Bool
  | .direct x y | .port _ x y _ => decide (x≠t.removed ∧ y≠t.removed)

def Tip.chain (t : Tip) : List GateMirror.Rule :=
  [.direct t.previous t.removed, .direct t.removed t.next, .port .tip t.removed t.removed t.slot]

def Tip.shortRules (t : Tip) (rs : List GateMirror.Rule) : List GateMirror.Rule :=
  .port .mark t.next t.previous t.slot :: rs.filter t.misses

inductive Action where
  | reverse
  | restore (tip : Tip)

def Action.geometry (n : Names) (S D : GateMirror.Stencil) : Action → Bool
  | .reverse => decide (S.kinds[0]? ≠ some .run) && n.matchesRows (S.rules.map turned) D.rules
  | .restore t => decide (t.previous≠t.removed ∧ t.next≠t.removed) &&
      n.matchesRows S.rules (t.shortRules D.rules) &&
      D.rules.all fun r => decide (r ∈ t.chain) || t.misses r

def Action.image (n : Names) (ks kt : List GateMirror.Kind) (w : Nat) : Action → Nat
  | .reverse => reindex n.ports ks kt (reversedWord ks w)
  | .restore _ => reindex n.ports ks kt w

def imagesAt (f : Nat → Nat) (src dst : List Nat) (addresses : Array Nat) : Bool :=
  let s := src.toArray
  let d := dst.toArray
  (List.range src.length).all fun i => decide (d[addresses[i]!]? = some (f s[i]!))

/-- A window refers to global source and destination indices. Different windows
can certify a long exceptional list without caching all reductions in one term. -/
def window (f : Nat → Nat) (src dst : List Nat) (addresses : Array Nat) (start count : Nat) : Bool :=
  let s := src.toArray
  let d := dst.toArray
  (List.range count).all fun k =>
    let i := start+k
    decide (d[addresses[i]!]? = some (f s[i]!))

theorem empty_window (f : Nat → Nat) (src dst : List Nat) (addresses : Array Nat) (start : Nat) :
    window f src dst addresses start 0 = true := rfl

theorem window_join {f : Nat → Nat} {src dst : List Nat} {addresses : Array Nat} {start n m : Nat}
    (left : window f src dst addresses start n = true)
    (right : window f src dst addresses (start+n) m = true) :
    window f src dst addresses start (n+m) = true := by
  unfold window at left right ⊢
  rw [List.range_add,List.all_append,Bool.and_eq_true_iff]
  refine ⟨left,?_⟩
  simpa only [List.all_map,Function.comp_def,Nat.add_assoc] using right

theorem checked_windows {f : Nat → Nat} {src dst : List Nat} {addresses : Array Nat}
    (whole : window f src dst addresses 0 src.length = true) :
    imagesAt f src dst addresses = true := by
  simpa only [window,imagesAt,Nat.zero_add] using whole

/-- When a source lists previously transformed words, transform just the entries
inside the current window. The bound ensures that the default array entry is
never consulted. -/
theorem window_map {f g : Nat → Nat} {src dst : List Nat} {addresses : Array Nat} {start count : Nat}
    (bound : start+count ≤ src.length)
    (checked : window (fun w => f (g w)) src dst addresses start count = true) :
    window f (src.map g) dst addresses start count = true := by
  unfold window at checked ⊢
  simp only [List.all_eq_true] at checked ⊢
  intro k hk
  have inside : start+k < src.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.1 hk) start) bound
  have item : (src.map g).toArray[start+k]! = g (src.toArray[start+k]!) := by
    rw [getElem!_pos _ _ (by simpa only [List.size_toArray,List.length_map] using inside),
      getElem!_pos _ _ (by simpa only [List.size_toArray] using inside)]
    simp only [List.getElem_toArray,List.getElem_map]
  rw [item]
  exact checked k hk

/-- The numerical page proves the physical rule inclusion and the exact index
of every source exception in the destination. -/
def Receipt (S D : GateMirror.Stencil) (old new : List Nat) : Prop :=
  ∃ (a : Action) (n : Names) (addresses : Array Nat),
    respects n S.kinds D.kinds = true ∧ a.geometry n S D = true ∧
    imagesAt (fun w => a.image n S.kinds D.kinds w) old new addresses = true

end Seven.GateSheet.Transfer
