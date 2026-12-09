module

public import Draft.Core.RunHead
public import Draft.Core.RunPin

@[expose] public section

/-!
# Distinct requested arcs at the first two tree edges

The first pair cannot contain the incoming arm port. If the second pair
were the reverse of the arm request, two different pentagons would share
the first tree edge. The remote ends of the two pin requests also differ.
-/

namespace Seven

open RunTable

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v : ℕ} {H : RunHead}

theorem RunHead.Valid.incoming_distinct (data : H.Valid G K u a b v) (girth : Girth5 G) :
    H.q ≠ H.t₀ ∧ H.q ≠ H.t₁ := by
  have pin := data.route.inside H.p (by simp [RunHead.nodes])
  have qa : Nb G H.q a := Or.inl data.entry
  refine ⟨fun e => girth.three H.q a u qa data.run.left (e.symm ▸ data.site₀.nb₃.symm), ?_⟩
  intro e
  exact girth.four H.q a u H.p data.arm₁.ac.symm (fun eq => data.run.leftOut (eq.symm ▸ pin))
    qa data.run.left data.site₀.nb₁ (e.symm ▸ data.site₁.nb₃)

/-- Either orientation of the first pin request is different from the reverse arm arc. -/
theorem RunHead.Valid.first_request (data : H.Valid G K u a b v) (girth : Girth5 G) (s : Bool) :
    (H.q,H.r) ≠ directed s H.t₁ H.t₀ := by
  obtain ⟨q₀, q₁⟩ := data.incoming_distinct girth
  cases s with
  | false => exact fun eq => q₀ (Prod.mk.inj eq).1
  | true => exact fun eq => q₁ (Prod.mk.inj eq).1

/-- A remote neighbour of the third site cannot also touch the first site. -/
theorem RunHead.Valid.remote_distinct (data : H.Valid G K u a b v) (girth : Girth5 G)
    {t : ℕ} (dt : Nb G H.d t) (out : t ∉ runCycle a b (H.nodes u)) : H.t₀ ≠ t := by
  have nd := data.route.distinct
  have ud : u ≠ H.d := fun eq => (List.nodup_cons.1 nd).1 (by simp [eq])
  have pt : H.p ≠ t := fun eq => out (by simp [runCycle, RunHead.nodes, ← eq])
  exact fun eq => girth.four u H.p H.d t ud pt data.site₀.nb₁ data.site₁.nb₂ dt (eq ▸ data.site₀.nb₃.symm)

/-- The apparently possible coincident endpoints force two pentagons on `u,p`. -/
theorem RunHead.Valid.no_twist (data : H.Valid G K u a b v) (o : Oriented G) (sep : NoSharedPentagon G)
    {t : ℕ} (dt : Nb G H.d t) (qt : H.q = t) (r₁ : H.r = H.t₁) : False := by
  have qr := data.outside H.q (by simp)
  have rr := data.outside H.r (by simp)
  simp only [runCycle, RunHead.nodes, Finset.mem_insert, List.mem_toFinset, List.mem_cons, not_or] at qr rr
  have nd := data.route.distinct
  have ui := data.run.leftIn
  have pi := data.route.inside H.p (by simp [RunHead.nodes])
  have di := data.route.inside H.d (by simp [RunHead.nodes])
  have ao := data.run.leftOut
  have bo := data.run.rightOut
  have ab : Nb G a b := Or.inl data.run.middle
  have distinct := o.ne_of_nb ab
  have ua := data.run.left.symm
  have first : PentPath G u a b H.r H.p := by
    refine ⟨?_, ua, ab, Nb.of_mem data.exit, r₁.symm ▸ data.site₁.nb₃.symm⟩
    simp only [RunHead.nodes, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd ⊢
    grind
  have second : PentPath G u a H.q H.d H.p := by
    refine ⟨?_, ua, Nb.of_mem' data.entry, qt.symm ▸ dt.symm, data.site₁.nb₂.symm⟩
    simp only [RunHead.nodes, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd ⊢
    grind
  exact data.arm₁.bc (sep _ _ _ _ _ _ _ _ data.site₀.nb₁ first second).2.1

theorem RunHead.Valid.second_request (data : H.Valid G K u a b v) (o : Oriented G) (girth : Girth5 G)
    (sep : NoSharedPentagon G) {t : ℕ} (dt : Nb G H.d t) (s : Bool) : (H.q,H.r) ≠ directed s t H.t₁ := by
  cases s with
  | false => exact fun eq => (data.incoming_distinct girth).2 (Prod.mk.inj eq).1
  | true => exact fun eq => data.no_twist o sep dt (Prod.mk.inj eq).1 (Prod.mk.inj eq).2

end Seven
