module

public import Draft.Core.ThroughFrameCheck
public import Draft.Core.DirectRequests

@[expose] public section

/-!
# Recovering the deleted edges and their named ports

Order each model edge by its two endpoint indices. Each missing edge
then has one actual requested pair, up to reversing its two endpoints.
Different missing edges have disjoint physical ports. This supplies the
distinct list of names used by the finite frame certificate.
-/

namespace Seven.Through.Frame
open PairTable

theorem missing_placement {D : Finset (ℕ × ℕ)} (sep : SeparatePorts D) {p : Port → ℕ}
    (outer : ∀ e ∈ D, ∀ w ∈ portPair e, ∃ i, p i = w) {g : Fin 8 → ℕ} (inj : Function.Injective g)
    {ms : List Edge} (nd : ms.Nodup) (ordered : ∀ e ∈ ms, e.1 < e.2)
    (missing : ∀ e ∈ ms, (g e.1,g e.2) ∈ D ∨ (g e.2,g e.1) ∈ D) :
    ms.length ≤ D.card ∧ (ends ms).Nodup ∧ ∃ f : Fin 8 → Port,
      (∀ i ∈ ends ms, p (f i) = g i) ∧ ((ends ms).map f).Nodup := by
  classical
  let pickup (e : Edge) := if (g e.1,g e.2) ∈ D then (g e.1,g e.2) else (g e.2,g e.1)
  have actual (e : Edge) (he : e ∈ ms) : pickup e ∈ D := by
    dsimp only [pickup]
    split_ifs with h
    · exact h
    · exact (missing e he).resolve_left h
  have endpoint {e : Edge} {x : Fin 8} (hx : x = e.1 ∨ x = e.2) : g x ∈ portPair (pickup e) := by
    rcases hx with rfl | rfl <;> simp only [pickup] <;> split <;> simp [portPair]
  have unique {e f : Edge} (he : e ∈ ms) (hf : f ∈ ms) (eq : pickup e = pickup f) : e = f := by
    have eord := ordered e he
    have ford := ordered f hf
    dsimp only [pickup] at eq
    split_ifs at eq <;> obtain ⟨a,b⟩ := Prod.mk.inj eq <;> have x := inj a <;> have y := inj b
    · exact Prod.ext x y
    · omega
    · omega
    · exact Prod.ext y x
  have subset : ms.toFinset.image pickup ⊆ D := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 he
    exact actual f (List.mem_toFinset.1 hf)
  have size := Finset.card_le_card subset
  rw [Finset.card_image_of_injOn (fun e he f hf => unique (List.mem_toFinset.1 he) (List.mem_toFinset.1 hf)),
    List.toFinset_card_of_nodup nd] at size
  have ndEnds : (ends ms).Nodup := by
    apply List.nodup_flatMap.2
    refine ⟨fun e he => by simp [ne_of_lt (ordered e he)],?_⟩
    apply List.Pairwise.imp_of_mem _ nd
    intro e f he hf different x xe xf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at xe xf
    exact different (unique he hf (sep.same (actual e he) (actual f hf) (endpoint xe) (endpoint xf)))
  have specified (i : Fin 8) (hi : i ∈ ends ms) : ∃ d, p d = g i := by
    obtain ⟨e,he,side⟩ := List.mem_flatMap.1 hi
    exact outer (pickup e) (actual e he) _ (endpoint (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using side))
  let f (i : Fin 8) := if h : i ∈ ends ms then (specified i h).choose else (0 : Port)
  have at_name (i : Fin 8) (hi : i ∈ ends ms) : p (f i) = g i := by
    simpa only [f,dite_eq_left hi] using (specified i hi).choose_spec
  exact ⟨size,ndEnds,f,at_name,ndEnds.map_on (fun i hi j hj same =>
    inj ((at_name i hi).symm.trans ((congrArg p same).trans (at_name j hj))))⟩

end Seven.Through.Frame
