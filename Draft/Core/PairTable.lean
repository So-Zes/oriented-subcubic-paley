module

public import Draft.Parts.Arcs.Calc

@[expose] public section

/-!
# Two requests on the small obstructions

Bits 8i+j record directed arcs on the eight possible vertex names. A short
cycle witness or a prescribed set of remaining arcs certifies each entry.
The witnesses here are the short cycles of the elementary closures and of
the four sporadic supports. The certificate is checked on every disjoint
pair of directed arcs, including both orders.
-/

namespace Seven
namespace PairTable

abbrev Edge := Fin 8 × Fin 8

def closing {V : Type*} (x y z : V) (flip long : Bool) : List (V × V) :=
  let (a,b) := if flip then (y,x) else (x,y)
  if long then [(a,z),(z,b)] else [(a,b)]

def diamond (flip long : Bool) : List Edge :=
  [(2,0),(2,1),(0,3),(1,3),(2,3)] ++ closing 0 1 4 flip long

def four (back flip₁ long₁ flip₂ long₂ : Bool) : List Edge :=
  (if back then [(2,0),(3,0),(2,1),(3,1)] else [(0,2),(0,3),(1,2),(1,3)]) ++
  closing 0 1 4 flip₁ long₁ ++ closing 2 3 5 flip₂ long₂

def index (e : Edge) : ℕ := 8 * e.1.val + e.2.val

theorem index_injective : Function.Injective index := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change 8 * a.val + b.val = 8 * c.val + d.val at h
  have hb := b.isLt
  have hd := d.isLt
  exact Prod.ext (Fin.ext (show a.val = c.val by omega)) (Fin.ext (show b.val = d.val by omega))

def packed : List Edge → ℕ
  | [] => 0
  | e :: rest => (2 ^ index e) ||| packed rest

theorem bit_iff (l : List Edge) (e : Edge) :
    (packed l).testBit (index e) = true ↔ e ∈ l := by
  induction l with
  | nil => simp [packed]
  | cons a l ih =>
    simp only [packed, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, index_injective.eq_iff, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def adj (m : ℕ) (a b : Fin 8) : Bool :=
  m.testBit (index (a,b)) || m.testBit (index (b,a))

theorem adj_of_bit {l : List Edge} {a b : Fin 8} (h : adj (packed l) a b = true) :
    Nb l.toFinset a b := by
  simpa [adj, Nb, bit_iff] using h

inductive Circuit where
  | tri (a b c : Fin 8)
  | quad (a b c d : Fin 8)

def Circuit.fits (m : ℕ) : Circuit → Bool
  | .tri a b c => adj m a b && adj m b c && adj m a c
  | .quad a b c d => decide (a ≠ c ∧ b ≠ d) && adj m a b && adj m b c && adj m c d && adj m d a

theorem Circuit.not_girth {l : List Edge} (c : Circuit) (h : c.fits (packed l) = true) :
    ¬ Girth5 l.toFinset := by
  intro g
  cases c with
  | tri a b c =>
    simp only [fits, Bool.and_eq_true] at h
    exact g.three a b c (adj_of_bit h.1.1) (adj_of_bit h.1.2) (adj_of_bit h.2)
  | quad a b c d =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ne, ne'⟩, ab⟩, bc⟩, cd⟩, da⟩ := h
    exact g.four a b c d ne ne' (adj_of_bit ab) (adj_of_bit bc) (adj_of_bit cd) (adj_of_bit da)

def witnesses : List Circuit :=
  [.tri 0 1 2, .quad 0 1 2 3, .tri 0 1 3, .quad 0 1 3 2, .quad 0 1 4 3,
   .quad 0 1 5 4, .quad 0 2 1 3, .quad 0 2 1 4, .tri 0 2 3, .quad 0 2 5 3,
   .quad 0 2 6 4, .quad 0 3 1 4, .tri 1 2 3, .quad 1 2 5 3, .quad 1 2 5 4,
   .quad 1 3 7 5, .quad 2 3 7 6, .tri 3 4 5, .quad 3 4 7 6, .quad 4 5 7 6, .tri 5 6 7]

/-- Cases (ii) and (iii) of §6.2, with either order in (iii). -/
def Refuses {V : Type*} (A : Finset (V × V)) (e f : V × V) : Prop :=
  ((e.1, f.2) ∈ A ∧ (f.1, e.2) ∈ A) ∨
  ((e.1, f.1) ∈ A ∧ (e.1, f.2) ∈ A ∧ (e.2, f.2) ∈ A) ∨
  ((f.1, e.1) ∈ A ∧ (f.1, e.2) ∈ A ∧ (f.2, e.2) ∈ A)

def refusesB (m : ℕ) (e f : Edge) : Bool :=
  let edge (a b : Fin 8) := m.testBit (index (a,b))
  (edge e.1 f.2 && edge f.1 e.2) ||
    (edge e.1 f.1 && edge e.1 f.2 && edge e.2 f.2) ||
    (edge f.1 e.1 && edge f.1 e.2 && edge f.2 e.2)

theorem refuses_of_bit {l : List Edge} {e f : Edge} (h : refusesB (packed l) e f = true) :
    Refuses l.toFinset e f := by
  simpa [refusesB, Refuses, bit_iff, or_assoc, and_assoc] using h

def Apart {V : Type*} (e f : V × V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

instance (e f : Edge) : Decidable (Apart e f) := by unfold Apart; infer_instance

def trim (l : List Edge) (e f : Edge) := l.filter fun a => a != e && a != f

theorem trim_eq (l : List Edge) (e f : Edge) :
    (trim l e f).toFinset = (l.toFinset.erase e).erase f := by
  ext a
  simp [trim, and_comm, and_left_comm, and_assoc]

def check (l : List Edge) : Bool :=
  l.all fun e => l.all fun f =>
    !decide (Apart e f) || (let m := packed (trim l e f)
                            witnesses.any (fun c => c.fits m) || refusesB m e f)

theorem check_sound {l : List Edge} (ok : check l = true) {e f : Edge} (he : e ∈ l) (hf : f ∈ l)
    (dis : Apart e f) :
    ¬ Girth5 ((l.toFinset.erase e).erase f) ∨ Refuses ((l.toFinset.erase e).erase f) e f := by
  simp only [check, List.all_eq_true] at ok
  have yes := ok e he f hf
  simp only [decide_eq_true dis, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at yes
  rw [← trim_eq]
  exact yes.imp (fun ⟨c, _, h⟩ => c.not_girth h) refuses_of_bit

/-- The cubic eight-vertex obstruction with two triangles. -/
def exceptional : List Edge :=
  [(1,0),(2,0),(2,1),(5,6),(5,7),(6,7),(3,0),(1,4),(4,3),(6,3),(7,4),(5,2)]

set_option maxRecDepth 10000 in
theorem diamonds_checked : ∀ a b, check (diamond a b) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem squares_checked : ∀ s a b c d, check (four s a b c d) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem sporadics_checked :
    (sporadic.all fun l => (l == exceptional) || (check l && check (l.map Prod.swap))) = true := by
  decide +kernel

end PairTable
end Seven
