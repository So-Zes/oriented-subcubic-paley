module

public import Draft.Core.NamedQueries

@[expose] public section

/-!
# One-arc request trees for a finite patch

A refusal discloses an actual directed arc between two outer neighbours.
At every later node a map of the exterior respects all disclosed arcs.
The search terminates either at a request with no directed edge, or when
a refusal would disclose a forbidden edge or both directions of an edge.
-/

namespace Seven.NamedQuery

variable {V : Type*} [DecidableEq V]

structure Query (V : Type*) where
  arc : Option (V × V)
  different : List (V × V)
  deriving DecidableEq

namespace Query

def direct (q : Query V) := q.arc.toList.toFinset
def ineq (q : Query V) := q.different.toFinset

theorem at_most_one (q : Query V) : q.direct.card ≤ 1 := by
  obtain ⟨a,rest⟩ := q
  cases a <;> simp [direct]

def Legal (q : Query V) (bound : ℕ) : Prop := Matched (q.direct ∪ q.ineq) ∧ q.ineq.card < bound

def Fits (q : Query V) (b : V → Fin 7) : Prop :=
  (∀ e ∈ q.direct, paley (b e.1) (b e.2)) ∧ ∀ e ∈ q.ineq, b e.1 ≠ b e.2

end Query

def Respects (K : Finset (V × V)) (b : V → Fin 7) := ∀ e ∈ K, paley (b e.1) (b e.2)

def Inconsistent (blocked : V → V → Prop) (K : Finset (V × V)) :=
  ∃ e ∈ K, blocked e.1 e.2 ∨ e.swap ∈ K

/-- Each successful query suffices for the same patch extension. The
continuation is needed only if the requested arc is refused. -/
def Wins (blocked : V → V → Prop) (bound : ℕ) (endOK : (V → Fin 7) → Prop) :
    Finset (V × V) → List (Query V) → Prop
  | K, [] => Inconsistent blocked K
  | K, q :: rest => q.Legal bound ∧ (∀ b, Respects K b → q.Fits b → endOK b) ∧
      ∀ e ∈ q.direct, Wins blocked bound endOK (insert e.swap K) rest

theorem realize_tree {G : Finset (ℕ × ℕ)} {n : ℕ} (failure : CoreFailure n G)
    (s : Stmt.ObstructionTheorem) (inner : ObstructionTipSquare) (ends : ShortAfterErase) (girth : Girth5 G)
    {X : Finset ℕ} (sub : X ⊆ supp G) (p : V → ℕ) (inj : Function.Injective p)
    (outer : ∀ v, OuterAt G X (p v)) {blocked : V → V → Prop}
    (banned : ∀ i j, blocked i j → (p i,p j) ∉ G) {finish : (V → Fin 7) → Prop}
    (plan : List (Query V)) (win : Wins blocked X.card finish ∅ plan) :
    ∃ f, QMap (del G X) f ∧ finish (f ∘ p) := by
  have play (K : Finset (V × V)) (qs : List (Query V)) (w : Wins blocked X.card finish K qs)
      (seen : ∀ e ∈ K, (p e.1,p e.2) ∈ G) : ∃ f, QMap (del G X) f ∧ finish (f ∘ p) := by
    induction qs generalizing K with
    | nil =>
      obtain ⟨e,he,forbid | opposite⟩ := w
      · exact False.elim (banned _ _ forbid (seen _ he))
      · exact False.elim (failure.graph.oriented _ _ (seen _ he) (seen _ opposite))
    | cons q qs ih =>
      obtain ⟨legal,success,later⟩ := w
      by_cases allowed : ∀ e ∈ q.direct, (p e.2,p e.1) ∉ G
      · obtain ⟨f,map,good⟩ := realize failure s inner ends girth sub p inj outer q.direct q.ineq
          legal.1 q.at_most_one legal.2 allowed
        refine ⟨f,map,success (f ∘ p) (fun e he => ?_) good⟩
        exact map.arc (mem_del.2 ⟨seen e he,(outer _).1,(outer _).1⟩)
      · push Not at allowed
        obtain ⟨e,he,opposite⟩ := allowed
        apply ih _ (later e he)
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | old
        · exact opposite
        · exact seen a old
  exact play ∅ plan win (by simp)

end Seven.NamedQuery
