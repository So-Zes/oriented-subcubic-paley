module

public import Draft.Core.EndPieces
public import Draft.Parts.Arcs.Short

@[expose] public section

/-!
# Local corners in forcing chains

At every vertex with three neighbours, a chain has either a triangle or
a four-cycle on which the two edges at that vertex have the same sense.
An equality-forcing half already has such a corner at both terminals.
-/

namespace Seven

open Finset

def ChainCorner (A : Finset (ℕ × ℕ)) (v : ℕ) : Prop :=
  (∃ p q, p ≠ q ∧ Nb A v p ∧ Nb A v q ∧ Nb A p q) ∨
  ∃ p q w s, p ≠ q ∧ w ≠ v ∧ SArc A s v p ∧ SArc A s v q ∧ Nb A p w ∧ Nb A q w

theorem ChainCorner.mono {A B : Finset (ℕ × ℕ)} {v : ℕ} (h : ChainCorner A v) (inc : A ⊆ B) :
    ChainCorner B v := by
  rcases h with ⟨p,q,pq,x,y,z⟩ | ⟨p,q,w,s,pq,wv,x,y,z,t⟩
  · exact Or.inl ⟨p,q,pq,x.mono inc,y.mono inc,z.mono inc⟩
  · exact Or.inr ⟨p,q,w,s,pq,wv,x.mono inc,y.mono inc,z.mono inc,t.mono inc⟩

namespace ChainCorner

private theorem square_at (s : Bool) {a b x y v : ℕ} (ab : a ≠ b) (xy : x ≠ y)
    (hv : v ∈ supp (Seven.square s a b x y)) : ChainCorner (Seven.square s a b x y) v := by
  rcases ChainEnds.square_sites.1 hv with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨x,y,b,s,xy,ab.symm,by cases s <;> simp [Seven.square],
      by cases s <;> simp [Seven.square],by cases s <;> simp [Seven.square,Nb],
      by cases s <;> simp [Seven.square,Nb]⟩
  · exact Or.inr ⟨x,y,a,s,xy,ab,by cases s <;> simp [Seven.square],
      by cases s <;> simp [Seven.square],by cases s <;> simp [Seven.square,Nb],
      by cases s <;> simp [Seven.square,Nb]⟩
  · exact Or.inr ⟨a,b,y,!s,ab,xy.symm,by cases s <;> simp [Seven.square],
      by cases s <;> simp [Seven.square],by cases s <;> simp [Seven.square,Nb],
      by cases s <;> simp [Seven.square,Nb]⟩
  · exact Or.inr ⟨a,b,x,!s,ab,xy,by cases s <;> simp [Seven.square],
      by cases s <;> simp [Seven.square],by cases s <;> simp [Seven.square,Nb],
      by cases s <;> simp [Seven.square,Nb]⟩

private theorem three_old {A B : Finset (ℕ × ℕ)} {v : ℕ} (full : Three (A ∪ B) v)
    (out : v ∉ supp B) : Three A v := by
  have old {w} (h : Nb (A ∪ B) v w) := (nb_union.1 h).resolve_right (fun near => out near.left_mem)
  obtain ⟨p,q,r,pq,pr,qr,ap,aq,ar⟩ := full
  exact ⟨p,q,r,pq,pr,qr,old ap,old aq,old ar⟩

private theorem gamma_at {x y a b : ℕ} (distinct : [x,y,a,b].Nodup) (v : ℕ)
    (hv : v ∈ supp {(a,x),(a,y),(x,b),(y,b),(a,b)}) :
    ChainCorner {(a,x),(a,y),(x,b),(y,b),(a,b)} v := by
  have all : v = x ∨ v = y ∨ v = a ∨ v = b := by
    simp only [supp_insert,supp_singleton,mem_union,mem_insert,mem_singleton] at hv
    tauto
  have ne : (x ≠ y ∧ x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) ∧ a ≠ b := by
    simpa [List.nodup_cons,not_or] using distinct
  rcases all with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨a,b,ne.2.2,by simp,by simp,by simp⟩
  · exact Or.inl ⟨a,b,ne.2.2,by simp,by simp,by simp⟩
  · exact Or.inl ⟨x,b,ne.1.2.2,by simp,by simp,by simp⟩
  · exact Or.inl ⟨x,a,ne.1.2.1,by simp,by simp,by simp⟩

private theorem forced {k : Bool} {A : Finset (ℕ × ℕ)} {x y : ℕ} (f : Forces k A x y) :
    (k = true → ChainCorner A x ∧ ChainCorner A y) ∧
    ∀ v ∈ supp A, v ≠ x → v ≠ y → Three A v → ChainCorner A v := by
  induction f with
  | @alpha x y _ =>
    refine ⟨fun eq => (Bool.false_ne_true eq).elim,?_⟩
    intro v hv vx vy _
    simp only [supp_singleton,mem_insert,mem_singleton] at hv
    exact (hv.elim vx vy).elim
  | @beta x y z distinct =>
    refine ⟨fun eq => (Bool.false_ne_true eq).elim,?_⟩
    intro v hv vx vy full
    have atZ : v = z := by
      simp only [supp_insert,supp_singleton,mem_union,mem_insert,mem_singleton] at hv
      tauto
    subst v
    obtain ⟨p,q,r,pq,pr,qr,a,b,c⟩ := full
    have only (w) (h : Nb {(x,z),(z,y)} z w) : w = x ∨ w = y := by
      simp only [nb_insert,nb_singleton] at h
      grind
    exact False.elim (by have := only p a; have := only q b; have := only r c; grind)
  | @gamma x y a b names =>
    refine ⟨fun _ => ⟨gamma_at names _ (by simp [supp_insert]),gamma_at names _ (by simp [supp_insert])⟩,
      fun v hv _ _ _ => gamma_at names v hv⟩
  | @square s A a b x y f _ _ xy ih =>
    let Q := Seven.square s a b x y
    have hit (v : ℕ) (hv : v ∈ supp Q) : ChainCorner (A ∪ Q) v := (square_at s f.ne xy hv).mono subset_union_right
    refine ⟨fun _ => ⟨hit x (ChainEnds.square_sites.2 (by tauto)),hit y (ChainEnds.square_sites.2 (by tauto))⟩,?_⟩
    intro v hv _ _ full
    by_cases inQ : v ∈ supp Q
    · exact hit v inQ
    have away : ¬ (v = a ∨ v = b ∨ v = x ∨ v = y) := fun cases => inQ (ChainEnds.square_sites.2 cases)
    rw [supp_union, mem_union] at hv
    have inA : v ∈ supp A := hv.resolve_right inQ
    exact (ih.2 v inA (fun eq => away (Or.inl eq)) (fun eq => away (Or.inr (Or.inl eq)))
      (three_old full inQ)).mono subset_union_left
  | @join A a b x y f _ _ _ ih =>
    refine ⟨fun eq => (Bool.false_ne_true eq).elim,?_⟩
    intro v hv vx vy full
    by_cases va : v = a
    · exact va.symm ▸ ((ih.1 rfl).1.mono subset_union_left)
    by_cases vb : v = b
    · exact vb.symm ▸ ((ih.1 rfl).2.mono subset_union_left)
    have out : v ∉ supp {(a,x),(y,b)} := by simp [supp_insert,va,vb,vx,vy]
    rw [supp_union, mem_union] at hv
    have inA : v ∈ supp A := hv.resolve_right out
    exact (ih.2 v inA va vb (three_old full out)).mono subset_union_left
  | swap _ ih =>
    exact ⟨fun eq => (ih.1 eq).symm,fun v hv vy vx full => ih.2 v hv vx vy full⟩

theorem chain {A B : Finset (ℕ × ℕ)} {x y v : ℕ} (left : Forces false A x y)
    (right : Forces true B x y) (overlap : supp A ∩ supp B = {x,y})
    (here : v ∈ supp (A ∪ B)) (full : Three (A ∪ B) v) : ChainCorner (A ∪ B) v := by
  have half := forced right
  by_cases vx : v = x
  · exact vx.symm ▸ (half.1 rfl).1.mono subset_union_right
  by_cases vy : v = y
  · exact vy.symm ▸ (half.1 rfl).2.mono subset_union_right
  have split : ¬ (v ∈ supp A ∧ v ∈ supp B) := by
    rintro ⟨ha,hb⟩
    have inPair : v ∈ ({x,y} : Finset ℕ) := overlap ▸ mem_inter.2 ⟨ha,hb⟩
    simp [vx,vy] at inPair
  rw [supp_union,mem_union] at here
  rcases here with ha | hb
  · exact ((forced left).2 v ha vx vy (three_old full (fun hb => split ⟨ha,hb⟩))).mono subset_union_left
  · have inB := three_old (B := A) (union_comm A B ▸ full) (fun ha => split ⟨ha,hb⟩)
    exact (half.2 v hb vx vy inB).mono subset_union_right

private theorem sporadic_degree {l : List (Fin 8 × Fin 8)} (listed : l ∈ sporadic) (g : Fin 8 → ℕ)
    (inj : Set.InjOn g (supp l.toFinset)) {v : ℕ} (hv : v ∈ supp (arcsOf g l)) :
    deg (arcsOf g l) v = 3 := by
  have ok : ∀ i ∈ supp l.toFinset, deg l.toFinset i = 3 := by
    simp only [sporadic,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> decide +kernel
  rw [arcsOf_eq_ren,supp_ren] at hv
  obtain ⟨i,hi,rfl⟩ := mem_image.1 hv
  rw [arcsOf_eq_ren,deg_ren inj hi]
  exact ok i hi

/-- A noncubic obstruction is a chain, so its three-neighbour sites have a corner. -/
theorem of_obstruction {T : Finset (ℕ × ℕ)} (bad : Obstruction T) {z v : ℕ}
    (low : z ∈ supp T) (thin : deg T z ≤ 2) (here : v ∈ supp T) (full : Three T v) :
    ChainCorner T v := by
  cases bad with
  | chain left right overlap => exact chain left right overlap here full
  | sporadic l hl g hg =>
    have high := sporadic_degree hl g hg low
    omega
  | sporadicRev l hl g hg =>
    rw [rev_eq_ren_swap,supp_rev] at low
    rw [rev_eq_ren_swap,deg_rev] at thin
    have high := sporadic_degree hl g hg low
    omega

end ChainCorner
end Seven
