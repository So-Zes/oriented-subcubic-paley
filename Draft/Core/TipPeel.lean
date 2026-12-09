module

public import Draft.Core.TipForms

@[expose] public section

/-!
# Erasing a low-degree internal vertex in a forcing half

The two old attachment vertices each have three neighbours after one
more square or pair of joining arcs is added. A low-degree internal
vertex must therefore belong to the preceding half. At the bottom of
the induction only the middle of the initial two-edge path can occur.
-/

namespace Seven.SquareChain

variable {A : Finset (ℕ × ℕ)} {a b x y z : ℕ}

private theorem started_square {s : Bool} (f : Forces false A a b) (hx : x ∉ supp A)
    (hy : y ∉ supp A) (xy : x ≠ y) (za : z ≠ a) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y)
    (prev : Pending A a b z) : Started (A ∪ Seven.square s a b x y) x y z := by
  have clear : z ∉ supp (Seven.square s a b x y) := by
    rw [ChainEnds.square_sites]
    tauto
  have eq := delete_new (A := A) clear
  have ax : a ≠ x := fun same => hx (same ▸ f.left_mem)
  have bx : b ≠ x := fun same => hx (same ▸ f.right_mem)
  have ay : a ≠ y := fun same => hy (same ▸ f.left_mem)
  have by' : b ≠ y := fun same => hy (same ▸ f.right_mem)
  have names : [a,b,x,y].Nodup := by simp [List.nodup_cons, f.ne, ax,bx,ay,by',xy]
  rcases prev with ⟨pa,pb,empty⟩ | ⟨p,q,n,H,r,t,k,pq,pa,pb,word,shape,ah,bh⟩
  · refine ⟨a,b,f.ne,pa.mono Finset.subset_union_left,pb.mono Finset.subset_union_left,base s,?_⟩
    rw [eq,empty,Finset.empty_union]
    exact .one s names
  · have Hsub : H ⊆ A := by
      have keep : H ⊆ del A {z} := shape ▸ Finset.subset_union_left
      exact keep.trans del_subset
    have fresh : ∀ v ∈ [a,b,x,y], v ∉ supp H := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ah
      · exact bh
      · exact fun h => hx (supp_mono Hsub h)
      · exact fun h => hy (supp_mono Hsub h)
    refine ⟨p,q,pq,pa.mono Finset.subset_union_left,pb.mono Finset.subset_union_left,next n s,?_⟩
    rw [eq,shape]
    exact word.add k s fresh names

private theorem pending_join (hx : x ∉ supp A) (hy : y ∉ supp A)
    (za : z ≠ a) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) (prev : Started A a b z) :
    Pending (A ∪ {(a,x),(y,b)}) x y z := by
  obtain ⟨p,q,pq,zp,zq,n,word⟩ := prev
  have clear : z ∉ supp (links true a b x y) := by rw [links_sites]; tauto
  have eq := delete_new (A := A) clear
  exact Or.inr ⟨p,q,n,del A {z},a,b,true,pq,zp.mono Finset.subset_union_left,
    zq.mono Finset.subset_union_left,word,eq,
    fun k => hx (supp_mono del_subset k),fun k => hy (supp_mono del_subset k)⟩

theorem forcing_tip {k : Bool} (f : Forces k A x y) : ∀ z ∈ supp A, z ≠ x → z ≠ y → ¬ Three A z →
    (k = true → Started A x y z) ∧ (k = false → Pending A x y z) := by
  induction f with
  | @alpha x y distinct =>
    intro z hz zx zy _
    simp only [supp_singleton,Finset.mem_insert,Finset.mem_singleton] at hz
    exact (hz.elim zx zy).elim
  | @beta x y m names =>
    intro z hz zx zy _
    have zm : z = m := by
      simp only [supp_insert,supp_singleton,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      tauto
    subst z
    refine ⟨fun eq => (Bool.false_ne_true eq).elim,fun _ => Or.inl ⟨by simp,by simp,?_⟩⟩
    ext e
    simp only [mem_del,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
    rintro ⟨rfl | rfl,h₁,h₂⟩
    · exact h₂ rfl
    · exact h₁ rfl
  | @gamma x y a b names =>
    intro z hz zx zy low
    have distinct : (x ≠ y ∧ x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) ∧ a ≠ b := by
      simpa [List.nodup_cons,not_or] using names
    have cases : z = a ∨ z = b := by
      simp only [supp_insert,supp_singleton,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      tauto
    rcases cases with rfl | rfl
    · exact (low ⟨x,y,b,distinct.1.1,distinct.1.2.2,distinct.2.1.2,by simp,by simp,by simp⟩).elim
    · exact (low ⟨x,y,a,distinct.1.1,distinct.1.2.1,distinct.2.1.1,by simp,by simp,by simp⟩).elim
  | @square s A a b x y child hx hy xy ih =>
    intro z hz zx zy low
    obtain ⟨ax,ay,bx,by'⟩ := square_nbs s a b x y
    have za : z ≠ a := by rintro rfl; exact low (three_new_pair child.left_mem hx hy xy ax ay)
    have zb : z ≠ b := by rintro rfl; exact low (three_new_pair child.right_mem hx hy xy bx by')
    have zA : z ∈ supp A := by
      simp only [supp_union,Finset.mem_union,ChainEnds.square_sites] at hz
      tauto
    have prev := (ih z zA za zb fun h => low (h.mono Finset.subset_union_left)).2 rfl
    exact ⟨fun _ => started_square child hx hy xy za zb zx zy prev,
      fun eq => (Bool.false_ne_true eq.symm).elim⟩
  | @join A a b x y child hx hy _ ih =>
    intro z hz zx zy low
    have pairs := forces_true_pairs child rfl
    have ax : Nb ({(a,x),(y,b)} : Finset (ℕ × ℕ)) a x := by simp
    have by' : Nb ({(a,x),(y,b)} : Finset (ℕ × ℕ)) b y := by simp
    have za : z ≠ a := by rintro rfl; exact low (three_add_leaf pairs.1 hx ax)
    have zb : z ≠ b := by rintro rfl; exact low (three_add_leaf pairs.2 hy by')
    have zA : z ∈ supp A := by
      change z ∈ supp (A ∪ links true a b x y) at hz
      rw [supp_union,Finset.mem_union,links_sites] at hz
      tauto
    have prev := (ih z zA za zb fun h => low (h.mono Finset.subset_union_left)).1 rfl
    exact ⟨fun eq => (Bool.false_ne_true eq).elim,fun _ => pending_join hx hy za zb zx zy prev⟩
  | swap child ih =>
    intro z hz zx zy low
    obtain ⟨yes,no⟩ := ih z hz zy zx low
    exact ⟨fun eq => (yes eq).swap,fun eq => (no eq).swap⟩

end Seven.SquareChain
