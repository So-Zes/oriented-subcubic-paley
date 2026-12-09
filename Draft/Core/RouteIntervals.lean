module

public import Draft.Core.RouteIndex

@[expose] public section

/-!
# Restricting an indexed induced route to an interval

Its two new ends have their preceding and following full-route vertices
as ports when the specified end contacts lie outside the blocking tree.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {D a b first last : ℕ} {v port : ℕ → ℕ}

def intervalSite (v : ℕ → ℕ) (a i : ℕ) := v (a+i)

theorem RouteIndex.interval (route : RouteIndex G K D v) (ab : a ≤ b) (bound : b ≤ D) :
    RouteIndex G K (b-a) (intervalSite v a) := by
  refine ⟨fun i h => route.inside (a+i) (by omega),?_,?_,?_,?_⟩
  · intro i hi j hj eq
    exact Nat.add_left_cancel (route.distinct (a+i) (by omega) (a+j) (by omega) eq)
  · intro i hi
    exact route.next (a+i) (by omega)
  · intro i hi j hj edge
    rcases route.adjacent (a+i) (by omega) (a+j) (by omega) edge with h | h <;> omega
  · intro i hi pos
    exact route.internal (a+i) (by omega) (by omega)

theorem RoutePorts.interval_ends (route : RouteIndex G K D v) (gap : a+2 ≤ b) (positive : 0 < a)
    (afterLast : b < D) (ports : RoutePorts G (b-a) (intervalSite v a) port first last)
    (firstOut : first ∉ K) (lastOut : last ∉ K) : port 0 = v (a-1) ∧ port (b-a) = v (b+1) := by
  have beforeG := (route.next (a-1) (by omega)).symm
  rw [show a-1+1=a by omega] at beforeG
  have left := ((ports.star 0 (by omega)).nb (v (a-1))).1 beforeG
  have rightG := route.next b afterLast
  have f : a+(b-a) = b := by omega
  have right := ((ports.star (b-a) le_rfl).nb (v (b+1))).1 (by simpa only [intervalSite,f] using rightG)
  have ba : b-a ≠ 0 := by omega
  have aside : v (a-1) ≠ v (a+1) := fun eq => by have h := route.distinct _ (by omega) _ (by omega) eq; omega
  have bside : v (b+1) ≠ v (a+(b-a-1)) := fun eq => by have h := route.distinct _ (by omega) _ (by omega) eq; omega
  have notFirst : v (a-1) ≠ first := fun eq => firstOut (eq ▸ route.inside _ (by omega))
  have notLast : v (b+1) ≠ last := fun eq => lastOut (eq ▸ route.inside _ (by omega))
  simp [prior,after,intervalSite,Ne.symm ba,notFirst,aside] at left
  simp [prior,after,intervalSite,ba,bside,notLast] at right
  exact ⟨left.symm,right.symm⟩

theorem RouteIndex.invert_sites (I : RouteIndex G K D v) : RouteIndex G K D (fun i => v (D-i)) := by
  refine ⟨fun i _ => I.inside _ (Nat.sub_le _ _),?_,?_,?_,?_⟩
  · intro i hi j hj eq
    have pos := I.distinct _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) eq
    omega
  · intro i hi
    have step := (I.next (D-(i+1)) (by omega)).symm
    simpa only [show D-(i+1)+1=D-i by omega] using step
  · intro i hi j hj near
    rcases I.adjacent _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) near with h | h <;> omega
  · intro i hi pos
    exact I.internal _ (by omega) (by omega)

end Seven
