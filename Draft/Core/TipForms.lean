module

public import Draft.Core.SquareWords
public import Draft.Parts.Arcs.Short

@[expose] public section

/-!
# A square word seen from one unclosed end

A true forcing half with a low-degree internal vertex starts at the
unclosed end of a sequence of squares. A false half is either the initial
two-edge path or a square word followed by the next pair of joining arcs.
-/

namespace Seven.SquareChain

variable {A : Finset (ℕ × ℕ)} {x y z : ℕ}

def Started (A : Finset (ℕ × ℕ)) (x y z : ℕ) : Prop :=
  ∃ p q, p ≠ q ∧ Nb A z p ∧ Nb A z q ∧ ∃ n, Word n (del A {z}) p q x y

def Pending (A : Finset (ℕ × ℕ)) (x y z : ℕ) : Prop :=
  (Nb A z x ∧ Nb A z y ∧ del A {z} = ∅) ∨
    ∃ p q n H u v s, p ≠ q ∧ Nb A z p ∧ Nb A z q ∧ Word n H p q u v ∧
      del A {z} = H ∪ links s u v x y ∧ x ∉ supp H ∧ y ∉ supp H

theorem Started.swap (h : Started A x y z) : Started A y x z := by
  obtain ⟨p,q,pq,zp,zq,n,word⟩ := h
  exact ⟨p,q,pq,zp,zq,n,word.swapR⟩

theorem Pending.swap (h : Pending A x y z) : Pending A y x z := by
  rcases h with basic | ⟨p,q,n,H,u,v,s,pq,zp,zq,word,eq,hx,hy⟩
  · exact Or.inl ⟨basic.2.1,basic.1,basic.2.2⟩
  · have same : links (!s) v u y x = links s u v x y := by
      cases s <;> simp [links,Finset.pair_comm]
    exact Or.inr ⟨p,q,n,H,v,u,!s,pq,zp,zq,word.swapR,by rw [same,eq],hy,hx⟩

theorem square_nbs (s : Bool) (a b c d : ℕ) :
    let H := Seven.square s a b c d
    Nb H a c ∧ Nb H a d ∧ Nb H b c ∧ Nb H b d := by
  cases s <;> simp [Seven.square,Nb]

def HasPair (A : Finset (ℕ × ℕ)) (a : ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ Nb A a u ∧ Nb A a v

theorem forces_true_pairs {k : Bool} (f : Forces k A x y) :
    k = true → HasPair A x ∧ HasPair A y := by
  intro t
  induction f with
  | alpha _ => contradiction
  | beta _ => contradiction
  | @gamma x y a b distinct =>
    have ab : a ≠ b := by rintro rfl; simp at distinct
    exact ⟨⟨a,b,ab,by simp,by simp⟩, ⟨a,b,ab,by simp,by simp⟩⟩
  | @square s A a b c d f _ _ _ _ =>
    obtain ⟨ac,ad,bc,bd⟩ := square_nbs s a b c d
    exact ⟨⟨a,b,f.ne,ac.symm.mono Finset.subset_union_right,bc.symm.mono Finset.subset_union_right⟩,
      ⟨a,b,f.ne,ad.symm.mono Finset.subset_union_right,bd.symm.mono Finset.subset_union_right⟩⟩
  | join _ _ _ _ _ => contradiction
  | swap f ih => exact (ih t).symm

theorem three_new_pair {A H : Finset (ℕ × ℕ)} {a c d : ℕ} (aA : a ∈ supp A)
    (freshC : c ∉ supp A) (freshD : d ∉ supp A) (cd : c ≠ d) (ac : Nb H a c) (ad : Nb H a d) :
    Three (A ∪ H) a := by
  obtain ⟨u,au⟩ := mem_supp.1 aA
  exact ⟨u,c,d,fun eq => freshC (eq ▸ au.right_mem),fun eq => freshD (eq ▸ au.right_mem),cd,
    au.mono Finset.subset_union_left,ac.mono Finset.subset_union_right,ad.mono Finset.subset_union_right⟩

theorem three_add_leaf {A H : Finset (ℕ × ℕ)} {a c : ℕ} (pair : HasPair A a)
    (fresh : c ∉ supp A) (ac : Nb H a c) : Three (A ∪ H) a := by
  obtain ⟨u,v,uv,au,av⟩ := pair
  exact ⟨u,v,c,uv,fun eq => fresh (eq ▸ au.right_mem),fun eq => fresh (eq ▸ av.right_mem),
    au.mono Finset.subset_union_left,av.mono Finset.subset_union_left,ac.mono Finset.subset_union_right⟩

theorem links_sites (s : Bool) (a b c d v : ℕ) :
    v ∈ supp (links s a b c d) ↔ v = a ∨ v = b ∨ v = c ∨ v = d := by
  cases s <;> simp [links] <;> tauto

theorem delete_new {B : Finset (ℕ × ℕ)} (outside : z ∉ supp B) :
    del (A ∪ B) {z} = del A {z} ∪ B := by
  rw [del_union,del_eq_self (Finset.disjoint_singleton_right.2 outside)]

end Seven.SquareChain
