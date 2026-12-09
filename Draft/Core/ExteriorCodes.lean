module

public import Draft.Core.PaletteCodes

@[expose] public section

/-!
# Certificate data for a directed drawing on ten names

The listed arcs are checked directly against the hundred-bit mask. The four
ports have degree two, and every arc of a four-vertex drawing has both ends
among the ports. Each packed colouring is checked on the listed arcs.
-/

namespace Seven.Bounded

abbrev V := Fin 10
abbrev E := V × V

def position (e : E) : Nat := 10 * e.1.val + e.2.val

def bits : List E → Nat
  | [] => 0
  | e :: l => 2 ^ position e ||| bits l

structure Entry where
  mask : Nat
  sites : Nat
  menu : Menu
  colours : Nat

def Entry.site (r : Entry) (i : Fin 4) : V := Fin.ofNat 10 ((r.sites >>> (4*i.val))%16)

def Entry.col (r : Entry) (k : Fin 4) (v : V) : Fin 7 := Fin.ofNat 7 ((r.colours >>> (30*k.val+3*v.val))%8)

def arcTest (a b : Fin 7) : Bool := decide ((b-a).val=1 ∨ (b-a).val=2 ∨ (b-a).val=4)

def listDegree (l : List E) (v : V) : Nat :=
  l.countP (fun e => decide (e.1=v)) + l.countP (fun e => decide (e.2=v))

def Entry.includesSite (r : Entry) (v : V) : Bool :=
  (List.finRange 4).any fun i => decide (r.site i=v)

def Entry.localTest (r : Entry) (l : List E) (k : Fin 4) : Bool :=
  match r.menu.data.1[k.val]? with
  | some j =>
    (l.all fun e => arcTest (r.col k e.1) (r.col k e.2)) &&
      (List.finRange 4).all fun i => decide (r.col k (r.site i) = point j i)
  | none => true

def Entry.localValid (r : Entry) (l : List E) : Prop :=
  r.mask = bits l ∧ l.Nodup ∧
    ((List.finRange 4).all fun a => (List.finRange 4).all fun b => decide (r.site a=r.site b → a=b))=true ∧
    ((List.finRange 4).all fun i => decide (listDegree l (r.site i)=2))=true ∧
    (r.menu.data.2=true → (l.all fun e => r.includesSite e.1 && r.includesSite e.2)=true) ∧
    ((List.finRange 4).all fun k => r.localTest l k)=true

instance (r : Entry) (l : List E) : Decidable (r.localValid l) := by
  unfold Entry.localValid
  infer_instance

def Entry.HasChecks (r : Entry) : Prop := ∃ l, r.localValid l

def allChecked : List Entry → Prop
  | [] => True
  | r :: l => r.HasChecks ∧ allChecked l

theorem allChecked_mem {l : List Entry} (known : allChecked l) {r : Entry} (mem : r ∈ l) : r.HasChecks := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    cases List.mem_cons.1 mem with
    | inl eq => rw [eq]; exact known.1
    | inr rest => exact ih known.2 rest

end Seven.Bounded
