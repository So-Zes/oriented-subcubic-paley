module

public import Draft.Core.ThetaPaths

@[expose] public section

/-! # Effective elements in a subdivided end piece

Both ends are theta graphs. Two limbs start with length two. The closing
limb has length one for a diamond and length two for a beta end. Give an
ordinary substitution weight one and a run weight two. Only an ordinary
substitution on the single-edge closing limb is omitted from the count.
-/

namespace Seven.Theta

def Compatible (p q r : ℕ) :=
  3≤p+q ∧ 3≤p+r ∧ 3≤q+r ∧
    ¬ (p+q=3 ∧ p+r=3) ∧ ¬ (p+q=3 ∧ q+r=3) ∧ ¬ (p+r=3 ∧ q+r=3)

instance (p q r : ℕ) : Decidable (Compatible p q r) := by unfold Compatible; infer_instance

private theorem apart_ne {a b : List ℕ} (sep : Apart a b) (pos : 0<a.length+b.length) : a≠b := by
  rintro rfl
  cases a with
  | nil => simp at pos
  | cons x l => exact sep x List.mem_cons_self List.mem_cons_self

theorem compatible {G : Finset (ℕ × ℕ)} {x y : ℕ} {p q r : List ℕ}
    (P : Path G x y p) (Q : Path G x y q) (R : Path G x y r)
    (pq : Apart p q) (pr : Apart p r) (qr : Apart q r)
    (lenP : 0<p.length) (lenQ : 0<q.length) (g : Girth5 G) (s : NoSharedPentagon G) :
    Compatible p.length q.length r.length := by
  refine ⟨pair_length P Q pq g (by omega),pair_length P R pr g (by omega),
    pair_length Q R qr g (by omega),?_,?_,?_⟩
  · exact fun h => apart_ne qr (by omega) (unique_five P Q R pq pr s h.1 h.2)
  · exact fun h => apart_ne pr (by omega) (unique_five Q P R pq.symm qr s (by omega) h.2)
  · exact fun h => apart_ne pq (by omega) (unique_five R P Q pr.symm qr.symm s (by omega) (by omega))

def occurs (v : Fin 3) : ℕ := if v.val=0 then 0 else 1

def counted (long : Bool) (a b c d e f : Fin 3) : ℕ :=
  occurs a+occurs b+occurs c+occurs d+
    (if long then occurs e+occurs f else if e.val=2 then 1 else 0)

def noRun (long : Bool) (a b c d e f : Fin 3) :=
  a.val<2 ∧ b.val<2 ∧ c.val<2 ∧ d.val<2 ∧ e.val<2 ∧ (long=true → f.val<2)

instance (long : Bool) (a b c d e f : Fin 3) : Decidable (noRun long a b c d e f) := by
  unfold noRun
  infer_instance

def lastLength (long : Bool) (e f : Fin 3) := if long then 1+e.val+f.val else e.val

/-- Two effective elements per end, with a third one for an end without a run. -/
theorem counted_lower : ∀ (long : Bool) (a b c d e f : Fin 3),
    Compatible (1+a.val+b.val) (1+c.val+d.val) (lastLength long e f) →
      2 ≤ counted long a b c d e f ∧ (noRun long a b c d e f → 3 ≤ counted long a b c d e f) := by
  decide +kernel

end Seven.Theta
