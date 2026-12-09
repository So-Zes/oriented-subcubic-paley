module

public import Draft.Core.RequestTips
public import Draft.Parts.Arcs.Chains

@[expose] public section

/-!
# The obstruction-end inputs to the request lemmas

A vertex whose only possible neighbours are a and b cannot have three
distinct neighbours. The four-cycle alternative in the arc library then
puts a and b at opposite corners. Robustness supplies a short cycle after
every single deletion.
-/

namespace Seven

theorem obstruction_tip_square : ObstructionTipSquare := by
  intro S bad z hz a b only
  rcases bad.inner z hz with ⟨i,j,k,ij,ik,jk,h₁,h₂,h₃⟩ | ⟨i,j,p,q,ij,pq,pz,qz,zi,zj,ip,jp,iq,jq⟩
  · have l := only i h₁
    have m := only j h₂
    have r := only k h₃
    grind
  · have cover (w : ℕ) (hw : w = a ∨ w = b) : w = i ∨ w = j := by
      have first := only i zi
      have second := only j zj
      grind
    refine ⟨p,q,pq,pz,qz,?_,?_,?_,?_⟩
    · exact (cover a (Or.inl rfl)).elim (fun e => e ▸ ip) (fun e => e ▸ jp)
    · exact (cover b (Or.inr rfl)).elim (fun e => e ▸ ip) (fun e => e ▸ jp)
    · exact (cover a (Or.inl rfl)).elim (fun e => e ▸ iq) (fun e => e ▸ jq)
    · exact (cover b (Or.inr rfl)).elim (fun e => e ▸ iq) (fun e => e ▸ jq)

end Seven
