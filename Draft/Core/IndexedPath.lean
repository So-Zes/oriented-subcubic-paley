module

public import Draft.Core.PathDrawing

@[expose] public section

/-!
# A track indexed in order along a path

Only the indices through d are used. Distinct path sites and exteriority
of their third contacts give every freshness premise in the path drawing.
The edge set explicitly includes each of the d successive arcs and each
of the d+1 port incidences.
-/

namespace Seven.AlternatingPath

open CleanWindow

def direction (k : Kind) : ℕ → Bool
  | 0 => k.pathOut
  | i+1 => !(direction k i)

def portDirection (k : Kind) : ℕ → Bool
  | 0 => k.portOut
  | i+1 => !(direction k i)

def sites (v : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {v 0}
  | i+1 => insert (v (i+1)) (sites v i)

def wires (k : Kind) (v t : ℕ → ℕ) : ℕ → Arcs
  | 0 => {signedEdge k.portOut (v 0) (t 0)}
  | i+1 => insert (signedEdge (direction k i) (v i) (v (i+1)))
      (insert (signedEdge (!(direction k i)) (v (i+1)) (t (i+1))) (wires k v t i))

theorem mem_sites {v : ℕ → ℕ} {x d : ℕ} : x ∈ sites v d ↔ ∃ i ≤ d, v i = x := by
  induction d with
  | zero => simp [sites,eq_comm]
  | succ d ih =>
    rw [sites,Finset.mem_insert,ih]
    constructor
    · rintro (eq | ⟨i, bound, eq⟩)
      · exact ⟨_,le_rfl,eq.symm⟩
      · exact ⟨i,by omega,eq⟩
    · rintro ⟨i,bound,eq⟩
      by_cases atEnd : i = d + 1
      · exact Or.inl (atEnd ▸ eq.symm)
      · exact Or.inr ⟨i,by omega,eq⟩

private theorem signed_sites {s : Bool} {z x y : ℕ} :
    z ∈ supp ({signedEdge s x y} : Arcs) ↔ z = x ∨ z = y := by
  cases s <;> simp [signedEdge,supp_singleton,or_comm]

theorem wires_support {k : Kind} {v t : ℕ → ℕ} {d x : ℕ} (h : x ∈ supp (wires k v t d)) :
    ∃ i ≤ d, v i = x ∨ t i = x := by
  induction d with
  | zero =>
    rcases signed_sites.1 h with e | e
    · exact ⟨0,le_rfl,Or.inl e.symm⟩
    · exact ⟨0,le_rfl,Or.inr e.symm⟩
  | succ d ih =>
    have split : wires k v t (d+1) =
        {signedEdge (direction k d) (v d) (v (d+1))} ∪
        ({signedEdge (!(direction k d)) (v (d+1)) (t (d+1))} ∪ wires k v t d) := by simp only [wires,Finset.singleton_union]
    rw [split,supp_union,supp_union] at h
    rcases Finset.mem_union.1 h with edge | rest
    · rcases signed_sites.1 edge with e | e
      · exact ⟨d,by omega,Or.inl e.symm⟩
      · exact ⟨_,le_rfl,Or.inl e.symm⟩
    · rcases Finset.mem_union.1 rest with edge | old
      · rcases signed_sites.1 edge with e | e
        · exact ⟨_,le_rfl,Or.inl e.symm⟩
        · exact ⟨_,le_rfl,Or.inr e.symm⟩
      · obtain ⟨i,bound,use⟩ := ih old
        exact ⟨i,by omega,use⟩

theorem frame_of_index (k : Kind) (v t : ℕ → ℕ) (d : ℕ)
    (nodup : ∀ i ≤ d, ∀ j ≤ d, v i = v j → i = j)
    (remote : ∀ i ≤ d, ∀ j ≤ d, t i ≠ v j) :
    Frame k (v 0) (t 0) d (direction k d) (v d) (t d) (sites v d) (wires k v t d) := by
  induction d with
  | zero => exact .first (remote 0 le_rfl 0 le_rfl)
  | succ d ih =>
    have old := ih (fun i hi j hj => nodup i (by omega) j (by omega))
      (fun i hi j hj => remote i (by omega) j (by omega))
    apply Frame.snoc old
    · intro used
      obtain ⟨i,bound,eq⟩ := mem_sites.1 used
      have bad := nodup i (by omega) (d+1) le_rfl eq
      omega
    · intro used
      obtain ⟨i,bound,h | h⟩ := wires_support used
      · have bad := nodup i (by omega) (d+1) le_rfl h
        omega
      · exact remote i (by omega) _ le_rfl h
    · intro used
      rcases Finset.mem_insert.1 used with same | used
      · exact remote _ le_rfl _ le_rfl same
      · obtain ⟨i,bound,eq⟩ := mem_sites.1 used
        exact remote _ le_rfl i (by omega) eq.symm

theorem port_wire (k : Kind) (v t : ℕ → ℕ) {i d : ℕ} (hi : i ≤ d) :
    signedEdge (portDirection k i) (v i) (t i) ∈ wires k v t d := by
  induction d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp [wires,portDirection]
  | succ d ih =>
    by_cases endeq : i = d+1
    · subst i
      simp [wires,portDirection]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih (by omega)))

theorem path_wire (k : Kind) (v t : ℕ → ℕ) {i d : ℕ} (hi : i < d) :
    signedEdge (direction k i) (v i) (v (i+1)) ∈ wires k v t d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases endeq : i = d
    · subst i
      exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih (by omega)))

end Seven.AlternatingPath
