module

public import Draft.Core.HitClusters
public import Draft.Core.PinGates

@[expose] public section

/-!
# The clustered reductions of a tree path

The finite family consists of the actual arc replacements of §11. A cluster
contains an element when it contains its old arc. Its effective elements
are computed from its own set of arcs even when the cluster contains more
than one obstruction.
-/

namespace Seven

open Finset

/-- The indices refer to the path starting at its first leaf. -/
inductive PinRange where
  | truncation (k l : ℕ)
  | fullPath (d : ℕ)
  | fork (d branch : ℕ)
deriving DecidableEq

/-- Permissible pinned positions in Proposition 12.1. -/
def PinRange.Allows (r : PinRange) (i : ℕ) : Prop :=
  match r with
  | .truncation k _ => 0 < i ∧ i + 2 ≤ k
  | .fullPath d => 0 < i ∧ i < d
  | .fork d b => 0 < i ∧ i < d ∧ 2 ≤ Nat.dist i b

/-- The bounds on the number of forbidden elements obtained from the
particular reduction, prior to the gate checks. -/
def PinRange.Budget (r : PinRange) (unusable runs : ℕ) : Prop :=
  match r with
  | .truncation _ _ => runs ≤ 3 ∧ unusable ≤ 4 ∧ (2 ≤ runs → unusable ≤ 3)
  | .fullPath _ => unusable + runs ≤ 4
  | .fork _ _ => unusable + runs ≤ 6

/-- Data at the end of §11 and the cluster decomposition of §13. The reserved
vertex is a deleted vertex of the tree path. Every arm used by a pin is an
old vertex of G different from it. -/
structure PathReduction (G : ArcPin.ArcSet) (m : ℕ) where
  H : ArcPin.ArcSet
  oriented : Oriented H
  subcubic : Subcubic H
  reserve : ℕ
  reserve_mem : reserve ∈ supp G
  old_sites : supp H ⊆ (supp G).erase reserve
  cluster : Fin m → ArcPin.ArcSet
  cluster_sub : ∀ i, cluster i ⊆ H
  disjoint : Pairwise fun i j => Disjoint (cluster i) (cluster j)
  covers : ∀ S ⊆ H, Obstruction S → ∃ i, S ⊆ cluster i
  elements : Finset ArcPin
  fresh : ∀ p ∈ elements, p.middle ∉ supp H
  arm_sites : ∀ p ∈ elements, p.middle ∈ (supp G).erase reserve
  one_old : ∀ p ∈ elements, ∀ q ∈ elements, p.middle = q.middle → p.old = q.old
  forbidden : Finset ArcPin
  runs : Finset ArcPin
  runCount : ℕ
  runs_le : runs.card ≤ runCount
  range : PinRange
  budget : range.Budget forbidden.card runCount
  position : ArcPin → ℕ
  slots : ∀ p ∈ elements \ forbidden, range.Allows (position p)
  unique_slot : Set.InjOn position ↑(elements \ forbidden)

namespace PathReduction

variable {G : ArcPin.ArcSet} {m : ℕ} (P : PathReduction G m)

def onCluster (i : Fin m) : Finset ArcPin :=
  P.elements.filter fun p => p.old ∈ P.cluster i

noncomputable def effective (i : Fin m) : Finset ArcPin := by
  classical
  exact (P.onCluster i).filter fun p => p.Effective (P.cluster i)

theorem mem_onCluster {i : Fin m} {p : ArcPin} :
    p ∈ P.onCluster i ↔ p ∈ P.elements ∧ p.old ∈ P.cluster i := mem_filter

theorem mem_effective {i : Fin m} {p : ArcPin} :
    p ∈ P.effective i ↔ p ∈ P.onCluster i ∧ p.Effective (P.cluster i) := by
  classical
  exact mem_filter

/-- The conclusions of the §14 gates. Only the fork case needs G2--G4. -/
structure GateBounds : Prop where
  few : ∀ i, (P.onCluster i ∩ P.runs).card ≤ 1 → 5 ≤ (P.effective i).card
  many : ∀ i, 2 ≤ (P.onCluster i ∩ P.runs).card → 4 ≤ (P.effective i).card
  zero : ∀ d b, P.range = .fork d b → P.runCount = 0 → ∀ i, ¬ P.effective i ⊆ P.forbidden
  one : ∀ d b, P.range = .fork d b → P.runCount = 1 → P.forbidden.card = 5 →
    ∀ i, P.effective i ≠ P.forbidden
  two : ∀ d b, P.range = .fork d b → P.runCount = 2 → P.forbidden.card = 4 →
    ∀ i, P.runs ⊆ P.onCluster i → P.effective i ≠ P.forbidden

private theorem reduction_bounds (gates : P.GateBounds) :
    Transversal.PinReduction P.onCluster P.effective P.forbidden P.runs P.runCount := by
  have budget := P.budget
  cases e : P.range with
  | truncation k l =>
    rw [e] at budget
    exact .truncation budget.1 budget.2.1 budget.2.2
  | fullPath d =>
    rw [e] at budget
    exact .fullPath budget
  | fork d b =>
    rw [e] at budget
    exact .fork budget (gates.zero d b e) (gates.one d b e) (gates.two d b e)

/-- Select one physical arm at each cluster. Its graph operation is effective
there, its old arc occurs there, and all selected positions are separated. -/
theorem representatives (gates : P.GateBounds) :
    ∃ f : Fin m → ArcPin, (∀ i, f i ∈ P.elements \ P.forbidden) ∧
      (∀ i, (f i).old ∈ P.cluster i ∧ (f i).Effective (P.cluster i)) ∧
      ∀ i j, i ≠ j → 2 ≤ Nat.dist (P.position (f i)) (P.position (f j)) := by
  have onSep : Pairwise fun i j => Disjoint (P.onCluster i) (P.onCluster j) := by
    intro i j ne
    exact disjoint_left.2 fun _ a b => disjoint_left.1 (P.disjoint ne)
      (P.mem_onCluster.1 a).2 (P.mem_onCluster.1 b).2
  have eligible {i : Fin m} {p : ArcPin} (hp : p ∈ P.effective i \ P.forbidden) :
      p ∈ P.elements \ P.forbidden :=
    mem_sdiff.2 ⟨(P.mem_onCluster.1 (P.mem_effective.1 (mem_sdiff.1 hp).1).1).1,
      (mem_sdiff.1 hp).2⟩
  obtain ⟨f, hf, dist⟩ := Transversal.choose_pins_of_gates P.onCluster P.effective
    P.forbidden P.runs P.runCount P.position onSep (fun _ _ h => (P.mem_effective.1 h).1)
    gates.few gates.many (P.reduction_bounds gates) P.runs_le
    (fun ha hb => P.unique_slot (eligible ha) (eligible hb))
  refine ⟨f, fun i => eligible (hf i), ?_, dist⟩
  intro i
  obtain ⟨a,b⟩ := P.mem_effective.1 (mem_sdiff.1 (hf i)).1
  exact ⟨(P.mem_onCluster.1 a).2, b⟩

end PathReduction
end Seven
