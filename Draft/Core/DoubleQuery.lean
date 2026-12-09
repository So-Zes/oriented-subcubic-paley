module

public import Draft.Core.QueryMasks
public import Draft.Core.TwoRequests

@[expose] public section

/-!
# Two-arc decision trees on named ports

A failed pair of requests can disclose any one of three lists of arcs.
Each such list is realised in the exterior by the same physical names.
The branches of the strategy store exactly the corresponding constraints.
-/

namespace Seven.NamedQuery
open PairTable

variable {V : Type*} [DecidableEq V]

def disclosures (e f : V × V) : Fin 3 → Finset (V × V) :=
  ![{(e.1,f.2),(f.1,e.2)}, {(e.1,f.1),(e.1,f.2),(e.2,f.2)},
    {(f.1,e.1),(f.1,e.2),(f.2,e.2)}]

def Seen (G : Finset (ℕ × ℕ)) (p : V → ℕ) (K : Finset (V × V)) :=
  ∀ e ∈ K, push p e ∈ G

private theorem seen_refusal {G : Finset (ℕ × ℕ)} {p : V → ℕ} {e f : V × V}
    (h : Refuses G (push p e) (push p f)) : ∃ j, Seen G p (disclosures e f j) := by
  rcases h with h | h | h
  · refine ⟨0,?_⟩
    intro a ha
    change a ∈ {(e.1,f.2),(f.1,e.2)} at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h.1
    · exact h.2
  · refine ⟨1,?_⟩
    intro a ha
    change a ∈ {(e.1,f.1),(e.1,f.2),(e.2,f.2)} at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · refine ⟨2,?_⟩
    intro a ha
    change a ∈ {(f.1,e.1),(f.1,e.2),(f.2,e.2)} at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2

theorem named_two {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) {X : Finset ℕ} (sub : X ⊆ supp G)
    (nonempty : X.Nonempty) (p : V → ℕ) (inj : Function.Injective p) (outer : ∀ v, OuterAt G X (p v))
    (e f : V × V) (matching : Matched {e,f}) (dis : Apart e f)
    (revE : (p e.2,p e.1) ∉ G) (revF : (p f.2,p f.1) ∉ G)
    (exceptional : ¬ ExceptionalRequest G X (push p e) (push p f)) :
    (∃ g, QMap (del G X) g ∧ paley (g (p e.1)) (g (p e.2)) ∧ paley (g (p f.1)) (g (p f.2))) ∨
      ∃ j, Seen G p (disclosures e f j) := by
  have ⟨sep,ne⟩ := matched_image matching p inj
  have image_eq : ({e,f} : Finset _).image (push p) = {push p e,push p f} := by simp
  rw [image_eq] at sep ne
  have physical : Apart (push p e) (push p f) :=
    ⟨inj.ne dis.1,inj.ne dis.2.1,inj.ne dis.2.2.1,inj.ne dis.2.2.2⟩
  have ports (a : ℕ × ℕ) (ha : a ∈ ({push p e,push p f} : Finset _)) (v : ℕ) (hv : v ∈ portPair a) :
      OuterAt G X v := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      simp only [portPair,push,Finset.mem_insert,Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl <;> apply outer
  rcases h.two_requests s tips girth sub (push p e) (push p f) physical ∅
      (by simpa using Finset.card_pos.2 nonempty) (by simpa using sep)
      (by simpa using ne) (by simpa using ports) with ⟨g,map,_⟩ | bad | bad | refused | bad
  · have requests := (qmap_union.1 map).2
    exact Or.inl ⟨g,(qmap_union.1 map).1,requests (push p e) (by simp),requests (push p f) (by simp)⟩
  · exact (revE bad).elim
  · exact (revF bad).elim
  · exact Or.inr (seen_refusal refused)
  · exact (exceptional bad).elim

inductive Plan (V : Type*) where
  | dead (tag : ℕ)
  | one (q : Query V)
  | two (e f : V × V) (rest : Fin 3 → Plan V)

namespace Plan

def Legal (ban : V → V → Prop) (impossible : ℕ → Finset (V × V) → Prop) (bound : ℕ) :
    (plan : Plan V) → Finset (V × V) → Prop
  | .dead tag, K => impossible tag K
  | .one q, _ => q.Legal bound ∧ ∀ e ∈ q.direct, ban e.2 e.1
  | .two e f qs, K => Matched {e,f} ∧ Apart e f ∧ ban e.2 e.1 ∧ ban f.2 f.1 ∧
      ∀ j, Legal ban impossible bound (qs j) (K ∪ disclosures e f j)

def Spectrum : Plan V → (V → Fin 7) → Prop
  | .dead _, _ => False
  | .one q, b => q.Fits b
  | .two e f qs, b => (paley (b e.1) (b e.2) ∧ paley (b f.1) (b f.2)) ∨
      ∃ j, Respects (disclosures e f j) b ∧ Spectrum (qs j) b

theorem realize {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) {X : Finset ℕ} (sub : X ⊆ supp G)
    (someX : X.Nonempty) (p : V → ℕ) (inj : Function.Injective p) (outer : ∀ v, OuterAt G X (p v))
    {ban : V → V → Prop} (noarc : ∀ i j, ban i j → (p i,p j) ∉ G)
    {impossible : ℕ → Finset (V × V) → Prop} (dead : ∀ t K, impossible t K → ¬ Seen G p K)
    (cut : ∀ e f, ¬ ExceptionalRequest G X e f) (plan : Plan V)
    {K : Finset (V × V)} (w : plan.Legal ban impossible X.card K) (seen : Seen G p K) :
    ∃ g, QMap (del G X) g ∧ plan.Spectrum (g ∘ p) := by
  induction plan generalizing K with
  | dead t => exact (dead t K w seen).elim
  | one q =>
    exact NamedQuery.realize h s tips short_after_erase girth sub p inj outer q.direct q.ineq
      w.1.1 q.at_most_one w.1.2 (fun e he => noarc _ _ (w.2 e he))
  | two e f qs ih =>
    obtain ⟨matched,apart,re,rf,later⟩ := w
    rcases named_two h s tips girth sub someX p inj outer e f matched apart
        (noarc _ _ re) (noarc _ _ rf) (cut _ _) with ⟨g,map,colors⟩ | ⟨j,facts⟩
    · exact ⟨g,map,Or.inl colors⟩
    · have combined : Seen G p (K ∪ disclosures e f j) :=
        fun a ha => (Finset.mem_union.1 ha).elim (seen a) (facts a)
      obtain ⟨g,map,colors⟩ := ih j (later j) combined
      exact ⟨g,map,Or.inr ⟨j,fun a ha => map.arc (mem_del.2
        ⟨facts a ha,(outer _).1,(outer _).1⟩),colors⟩⟩

end Plan
end Seven.NamedQuery
