module

public import Draft.Core.GrownSquare
public import Draft.Core.SquareChainTable

@[expose] public section

/-!
# Checking a certificate for an enlarged square

For a fixed secondary strategy, six bits for each normalized boundary
quadruple give the colours of the two absorbed vertices. The kernel
checks the three arcs and looks up the old square relation.
-/

namespace Seven.SquareGrow
open SquareMasks

def requests : Strategy → List (Fin 4 × Fin 4)
  | .arc i j => [(i,j)]
  | .twoArcs i j k l => [(i,j),(k,l)]
  | _ => []

structure Row where
  o : Fin 256
  i : Fin 4
  j : Fin 4
  x : Bool
  y : Bool
  choice : Strategy
  witness : ℕ

private def tuple (a b c : Fin 7) : Labels := ![0,a,b,c]

private theorem tuple_index : ∀ a b c : Fin 7, index (tuple a b c) = 49*a.val + 7*b.val + c.val := by
  decide +kernel

private theorem tuple_at_zero {b : Labels} (normal : b 0 = 0) : tuple (b 1) (b 2) (b 3) = b := by
  funext j
  fin_cases j
  · exact normal.symm
  · rfl
  · rfl
  · rfl

theorem square_of_hit (o : ℕ) (b : Labels)
    (hit : SquareChain.has (squareMask o) (b 0) (b 1) (b 2) (b 3) = true) :
    ∃ a, SquareMasks.Fits o a b := by
  let u := tuple (b 1-b 0) (b 2-b 0) (b 3-b 0)
  have normal : u 0 = 0 := rfl
  have valid : (squareMask o).testBit (index u) = true := by
    rw [show index u = _ from tuple_index ..]
    exact hit
  obtain ⟨a,fit⟩ := square_bit normal valid
  have eq : (fun j => u j + b 0) = b := by
    funext j
    fin_cases j <;> simp [u,tuple]
  exact ⟨_,eq ▸ fit.translate (b 0)⟩

theorem Fits.translate {o i j x y b} (h : Fits o i j x y b) (k : Fin 7) :
    Fits o i j x y (fun v => b v+k) := by
  obtain ⟨p,q,a,arc,pi,qj,old⟩ := h
  refine ⟨p+k,q+k,fun v => a v+k,(incident_translate true ..).2 arc,
    (incident_translate ..).2 pi,(incident_translate ..).2 qj,?_⟩
  have eq : (fun v => replace b i j p q v + k) =
      replace (fun v => b v+k) i j (p+k) (q+k) := by
    funext v
    simp only [replace]
    split_ifs <;> rfl
  exact eq ▸ old.translate k

private def bit (s : Bool) (p q : Fin 7) := (near s p).testBit q.val

def Row.sample (r : Row) (mask accept : ℕ) (a b c : Fin 7) : Bool :=
  let n := 49*a.val+7*b.val+c.val
  let labels := tuple a b c
  let choice := (r.witness >>> (6*n)) % 64
  let p := Fin.ofNat 7 (choice / 7)
  let q := Fin.ofNat 7 choice
  let old := replace labels r.i r.j p q
  !(accept.testBit n) || (bit true q p && (bit r.x p (labels r.i) && (bit r.y q (labels r.j) &&
    SquareChain.has mask (old 0) (old 1) (old 2) (old 3))))

def Row.valid (r : Row) : Bool :=
  let mask := squareMask r.o.val
  let accept := r.choice.mask
  decide r.choice.Legal && ((requests r.choice).isEmpty &&
    decide (∀ a b c : Fin 7, r.sample mask accept a b c = true))

theorem Row.legal {r : Row} (valid : r.valid = true) : r.choice.Legal :=
  of_decide_eq_true (Bool.and_eq_true_iff.1 valid).1

theorem Row.no_arcs {r : Row} (valid : r.valid = true) : requests r.choice = [] :=
  List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 valid).2).1

private theorem Row.normal_fit {r : Row} (valid : r.valid = true) {b : Labels} (normal : b 0 = 0)
    (good : r.choice.Realizes b) : Fits r.o r.i r.j r.x r.y b := by
  have all : ∀ a u v : Fin 7, r.sample (squareMask r.o.val) r.choice.mask a u v = true :=
    of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 valid).2).2
  have hit := all (b 1) (b 2) (b 3)
  have flag := (Strategy.mask_bit normal r.choice).2 good
  rw [← tuple_at_zero normal,tuple_index] at flag
  simp only [Row.sample,flag,Bool.not_true,Bool.false_or,tuple_at_zero normal,
    Bool.and_eq_true,bit,near_bit] at hit
  exact ⟨_,_,_, hit.1,hit.2.1,hit.2.2.1,(square_of_hit _ _ hit.2.2.2).choose_spec⟩

theorem Row.fits {r : Row} (valid : r.valid = true) {b : Labels} (good : r.choice.Realizes b) :
    Fits r.o r.i r.j r.x r.y b := by
  let v : Labels := fun j => b j + (-b 0)
  have normal : v 0 = 0 := by simp [v]
  have joined := r.normal_fit valid normal (r.choice.realize_translate good (-b 0))
  simpa [v,add_assoc] using joined.translate (b 0)

end Seven.SquareGrow
