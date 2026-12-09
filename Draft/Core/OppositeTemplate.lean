module

public import Draft.Core.OppositeCycle
public import Draft.Core.IndexedPath

@[expose] public section

/-!
# A graph template for the two opposite-mark contradictions

The cycle edges, its two incidences to the path endpoints, and its three
or four surviving contacts are named edges in the ambient arc set.
-/

namespace Seven.OppositeMarks

open AlternatingPath CleanWindow

def Mode.length (m : Mode) := if m.pentagon then 5 else 6

def rimSet (m : Mode) (rim : ℕ → ℕ) := (Finset.range m.length).image rim

theorem mem_rimSet {m : Mode} {r : ℕ → ℕ} {w : ℕ} :
    w ∈ rimSet m r ↔ ∃ i < m.length, r i = w := by simp [rimSet]

def ringArcs (pent : Bool) (v : ℕ → ℕ) : Arcs :=
  {(v 0,v 1),(v 1,v 2),(v 2,v 3),(v 3,v 4)} ∪
    if pent then {(v 4,v 0)} else {(v 4,v 5),(v 5,v 0)}

def contactArcs (m : Mode) (rim : ℕ → ℕ) (first last : ℕ) (ports : Axis → ℕ) : Arcs :=
  {signedEdge m.start.1 (rim m.start.2) first, signedEdge m.finish.1 (rim m.finish.2) last,
   signedEdge m.qOut (rim 0) (ports .q), signedEdge m.rOut (rim 3) (ports .r),
   signedEdge m.third.1 (rim m.third.2) (ports .z)} ∪
    match m.fourth with
    | none => ∅
    | some t => {signedEdge t.1 (rim t.2) (ports .h)}

private theorem slot_bounds : ∀ m : Mode, 4 < m.length ∧ m.start.2 < m.length ∧
    m.finish.2 < m.length ∧ m.third.2 < m.length ∧
    m.fourth.all (fun t => t.2 < m.length) = true := by
  intro m
  cases m with
  | pent s q r => cases s <;> cases q <;> cases r <;> decide +kernel
  | v2 q r => cases q <;> cases r <;> decide +kernel
  | v1InIn | v1InOut | v1OutIn | leaf => decide +kernel

theorem Coloured.on_ring {m : Mode} {b : Boundary} {x y : Colour} {a h : ℕ → Colour}
    (c : Coloured m b x y a) {rim : ℕ → ℕ} (known : ∀ i < m.length, h (rim i) = a i) :
    QMap (ringArcs m.pentagon rim) h := by
  have four := (slot_bounds m).1
  obtain ⟨c0,c1,c2,c3,endpoints⟩ := c.cycle
  intro e he
  rcases Finset.mem_union.1 he with old | close
  · simp only [Finset.mem_insert,Finset.mem_singleton] at old
    rcases old with rfl | rfl | rfl | rfl
    · change paley (h (rim 0)) (h (rim 1))
      rwa [known _ (by omega),known _ (by omega)]
    · change paley (h (rim 1)) (h (rim 2))
      rwa [known _ (by omega),known _ (by omega)]
    · change paley (h (rim 2)) (h (rim 3))
      rwa [known _ (by omega),known _ (by omega)]
    · change paley (h (rim 3)) (h (rim 4))
      rwa [known _ (by omega),known _ four]
  · cases p : m.pentagon with
    | true =>
      simp only [p,ite_true,Finset.mem_singleton] at close
      subst e
      change paley (h (rim 4)) (h (rim 0))
      rw [known _ four,known _ (by omega)]
      simpa only [p,ite_true] using endpoints
    | false =>
      have six : m.length = 6 := by simp [Mode.length,p]
      simp only [p,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_singleton] at close endpoints
      rcases close with rfl | rfl
      · exact (known _ four).symm ▸ (known _ (by omega : 5 < m.length)).symm ▸ endpoints.1
      · exact (known _ (by omega : 5 < m.length)).symm ▸ (known _ (by omega : 0 < m.length)).symm ▸ endpoints.2

theorem Coloured.on_contacts {m : Mode} {b : Boundary} {x y : Colour} {a h : ℕ → Colour}
    (c : Coloured m b x y a) {rim : ℕ → ℕ} {start last : ℕ} {ports : Axis → ℕ}
    (known : ∀ i < m.length, h (rim i) = a i) (hx : h start = x) (hy : h last = y)
    (outer : ∀ i, h (ports i) = coord b i) : QMap (contactArcs m rim start last ports) h := by
  obtain ⟨four,ps,pf,pz,ph⟩ := slot_bounds m
  intro e he
  rcases Finset.mem_union.1 he with base | extra
  · simp only [Finset.mem_insert,Finset.mem_singleton] at base
    rcases base with rfl | rfl | rfl | rfl | rfl
    · exact signed_edge_iff.2 (by rw [known _ ps,hx]; exact c.start)
    · exact signed_edge_iff.2 (by rw [known _ pf,hy]; exact c.finish)
    · exact signed_edge_iff.2 (by rw [known _ (by omega : 0 < m.length),outer]; exact c.q)
    · exact signed_edge_iff.2 (by rw [known _ (by omega : 3 < m.length),outer]; exact c.r)
    · exact signed_edge_iff.2 (by rw [known _ pz,outer]; exact c.z)
  · cases at_h : m.fourth with
    | none => simp [at_h] at extra
    | some t =>
      have edge : e = signedEdge t.1 (rim t.2) (ports .h) := by simpa only [at_h,Finset.mem_singleton] using extra
      subst e
      have bound : t.2 < m.length := by simpa [at_h] using ph
      exact signed_edge_iff.2 (by rw [known _ bound,outer]; exact c.h t at_h)

end Seven.OppositeMarks
