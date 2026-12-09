module

public import Draft.Core.SquareRequestKeys
public import Draft.Core.BetaKeys0
public import Draft.Core.BetaKeys1
public import Draft.Core.BetaKeys2
public import Draft.Core.BetaKeys3
public import Draft.Core.BetaTranslate

@[expose] public section

/-!
# Locating the beta certificate for a requested arc

Every directed request of a primary square appears as a certificate key.
The two unused port names in that key complete the requested ordered pair
to a permutation of the boundary.
-/

namespace Seven.BetaChart
open SquareMasks

private def keys := keys0 ++ keys1 ++ keys2 ++ keys3

private def tag (r : Key) : SquareRequests.Site :=
  ⟨r.o,r.i,r.j⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem listed : keys.map tag = SquareRequests.sites := by decide +kernel

private theorem read {e : Key} (h : e ∈ keys) : e.valid=true := by
  simp only [keys,List.mem_append,or_assoc] at h
  rcases h with h | h | h | h
  · exact valid0 e h
  · exact valid1 e h
  · exact valid2 e h
  · exact valid3 e h

set_option maxRecDepth 16000 in
theorem coverage (o : Fin 256) (i j : Fin 4) (asked : (i,j) ∈ SquareGrow.requests (strategy o)) :
    ∃ e : Key, e.o=o ∧ e.i=i ∧ e.j=j ∧ e.facts := by
  obtain ⟨e,mem,eo,ei,ej⟩ : ∃ e ∈ keys, e.o=o ∧ e.i=i ∧ e.j=j :=
    SquareRequests.find_site keys tag listed o i j asked
  exact ⟨e,eo,ei,ej,of_decide_eq_true (read mem)⟩

end Seven.BetaChart
