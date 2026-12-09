module

public import Draft.Core.QuerySpectrum
public import Draft.Core.EndRobust
public import Draft.Parts.Arcs.Labels
public import Draft.Parts.Arcs.Sparse

@[expose] public section

/-!
# One-pair requests with coincident outer names

Only the endpoints of the current request must be distinct. Other ports
may coincide. A single inequality follows from an already present arc
or from requesting one direction of the pair.
-/

namespace Seven.NamedQuery

variable {V : Type*} [DecidableEq V]

def onePair (away : V → V → Bool) (q : Query V) : Bool :=
  match q.arc,q.different with
  | none,[] => true
  | none,[e] => away e.1 e.2
  | some e,[] => away e.1 e.2
  | _,_ => false

private theorem one_move {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (girth : Girth5 G)
    {X : Finset ℕ} (hn : X.Nonempty) (sub : X ⊆ supp G) (p : V → ℕ) (outer : ∀ i, OuterAt G X (p i))
    (away : V → V → Bool) (different : ∀ i j, away i j = true → p i ≠ p j) (q : Query V)
    (safe : onePair away q = true) (legal : ∀ e ∈ q.direct, (p e.2,p e.1) ∉ G) :
    ∃ f, QMap (del G X) f ∧ q.Fits (f ∘ p) := by
  rcases q with ⟨arc,ds⟩
  cases arc with
  | none =>
    cases ds with
    | nil =>
      obtain ⟨f,hf⟩ := h.graph.maps_del' sub hn
      exact ⟨f,hf,by simp [Query.Fits,Query.direct,Query.ineq]⟩
    | cons e ds =>
      cases ds with
      | cons a l => contradiction
      | nil =>
        have diff := different e.1 e.2 safe
        by_cases reverse : (p e.2,p e.1) ∈ G
        · obtain ⟨f,hf⟩ := h.graph.maps_del' sub hn
          have ne := (paley_ne (hf.arc (mem_del.2 ⟨reverse,(outer _).1,(outer _).1⟩))).symm
          exact ⟨f,hf,by simpa [Query.Fits,Query.direct,Query.ineq] using ne⟩
        · obtain ⟨f,hf,colour⟩ := h.one_arc s short_after_erase girth hn sub (outer _) (outer _) diff reverse
          exact ⟨f,hf,by simpa [Query.Fits,Query.direct,Query.ineq] using paley_ne colour⟩
  | some e =>
    cases ds with
    | cons a l => contradiction
    | nil =>
      obtain ⟨f,hf,colour⟩ := h.one_arc s short_after_erase girth hn sub (outer _) (outer _)
        (different _ _ safe) (legal e (by simp [Query.direct]))
      exact ⟨f,hf,by simpa [Query.Fits,Query.direct,Query.ineq] using colour⟩

theorem realize_one_pair_plan {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (girth : Girth5 G)
    {X : Finset ℕ} (hn : X.Nonempty) (sub : X ⊆ supp G) (p : V → ℕ) (outer : ∀ i, OuterAt G X (p i))
    {blocked : V → V → Prop} (banned : ∀ i j, blocked i j → (p i,p j) ∉ G)
    (away : V → V → Bool) (different : ∀ i j, away i j = true → p i ≠ p j)
    (plan : List (Query V)) (legal : Playable blocked X.card ∅ plan)
    (simple : plan.all (onePair away) = true) :
    ∃ f, QMap (del G X) f ∧ spectrum plan (f ∘ p) := by
  have play (K : Finset (V × V)) (qs : List (Query V)) (works : Playable blocked X.card K qs)
      (simple : qs.all (onePair away) = true) (seen : ∀ e ∈ K, (p e.1,p e.2) ∈ G) :
      ∃ f, QMap (del G X) f ∧ spectrum qs (f ∘ p) := by
    induction qs generalizing K with
    | nil =>
      obtain ⟨e,he,ban | opposite⟩ := works
      · exact (banned _ _ ban (seen _ he)).elim
      · exact (h.graph.oriented _ _ (seen _ he) (seen _ opposite)).elim
    | cons q qs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at simple
      by_cases allowed : ∀ e ∈ q.direct, (p e.2,p e.1) ∉ G
      · obtain ⟨f,hf,ok⟩ := one_move h s girth hn sub p outer away different q simple.1 allowed
        exact ⟨f,hf,Or.inl ok⟩
      · push Not at allowed
        obtain ⟨e,he,opposite⟩ := allowed
        have seen' : ∀ a ∈ insert e.swap K, (p a.1,p a.2) ∈ G := by
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | old
          · exact opposite
          · exact seen _ old
        obtain ⟨f,hf,next⟩ := ih _ (works.2 e he) simple.2 seen'
        exact ⟨f,hf,Or.inr ⟨e,he,hf.arc (mem_del.2 ⟨opposite,(outer _).1,(outer _).1⟩),next⟩⟩
  exact play ∅ plan legal simple (by simp)

end Seven.NamedQuery
