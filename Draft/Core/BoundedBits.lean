module

public import Draft.Core.BoundedEntry

@[expose] public section

/-!
# Bit operations for finite exterior drawings

The ten by ten edge mask is closed under intersection and erasing a
present arc. A vertex-pair mask keeps exactly the arcs incident with
neither of the two vertices.
-/

namespace Seven.Bounded

def edges : List E := (List.finRange 10).flatMap fun a => (List.finRange 10).map (fun b => (a,b))

private theorem every (e : E) : e ∈ edges := by
  rcases e with ⟨a,b⟩
  exact List.mem_flatMap.2 ⟨a,List.mem_finRange _,List.mem_map.2 ⟨b,List.mem_finRange _,rfl⟩⟩

theorem position_inj : Function.Injective position := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  change 10*a.val+b.val=10*c.val+d.val at same
  have hb := b.isLt
  have hd := d.isLt
  have ac : a.val=c.val := by omega
  have bd : b.val=d.val := by omega
  exact Prod.ext (Fin.ext ac) (Fin.ext bd)

theorem bits_iff (l : List E) (e : E) : (bits l).testBit (position e)=true ↔ e∈l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      position_inj.eq_iff,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def code (A : Finset E) := bits (edges.filter fun e => e ∈ A)

theorem graph_code (A : Finset E) : graph (code A)=A := by
  ext e
  simp [code,bits_iff,every]

theorem graph_and (a b : ℕ) : graph (a &&& b)=graph a ∩ graph b := by
  ext e
  simp [Nat.testBit_and,Bool.and_eq_true]

theorem graph_mono {a b : ℕ} (subset : a &&& b=a) : graph a ⊆ graph b := by
  have inter : graph a ∩ graph b=graph a := (graph_and a b).symm.trans (congrArg graph subset)
  exact inter ▸ Finset.inter_subset_right

def omitArc (a : ℕ) (e : E) := a ^^^ 2^(position e)

theorem graph_omit {a : ℕ} {e : E} (edge : e ∈ graph a) : graph (omitArc a e)=(graph a).erase e := by
  ext f
  by_cases same : e=f
  · subst f
    simp [omitArc,Nat.testBit_xor,edge_mem.1 edge]
  · have uneven : position e ≠ position f := position_inj.ne same
    have ne : f ≠ e := fun h => same h.symm
    simp [omitArc,Nat.testBit_xor,uneven,ne]

def cutPair (m : ℕ) (p q : V) : ℕ := m &&& code (del Finset.univ {p,q})

theorem graph_pair (m : ℕ) (p q : V) : graph (cutPair m p q)=del (graph m) {p,q} := by
  rw [cutPair,graph_and,graph_code]
  ext e
  simp

end Seven.Bounded
