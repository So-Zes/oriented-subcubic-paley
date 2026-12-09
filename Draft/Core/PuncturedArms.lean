module

public import Draft.Core.ArmTips
public import Draft.Core.JointSquare
public import Draft.Core.SeparatedCaps

@[expose] public section

/-!
# Two requests puncture opposite caps

Every arm contains an end piece that cannot fit in the old exterior
without a requested arc. Thus an intervening square and its two joining
pairs all survive in the original graph. One common neighbour at its
preceding pair survives as well and the interior square can be reduced.
-/

namespace Seven.SquareChain
open ChainEnds

private theorem link_hits (r : Bool) {p q a b : ℕ} {l : List ℕ}
    (hits : (p ∈ l ∧ q ∈ l) ∨ (a ∈ l ∧ b ∈ l)) {d : ℕ × ℕ}
    (hd : d ∈ links r p q a b) : d.1 ∈ l ∨ d.2 ∈ l := by
  cases r <;> simp only [links,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_singleton] at hd <;>
    rcases hd with rfl | rfl <;> dsimp <;> tauto

private theorem Last.joined {n G X L R u v a b} {e f : ℕ × ℕ} (r : Bool)
    (tail : Last L u v) (right : Arm R a b) (sep : Disjoint (supp L) (supp R))
    (failure : CoreFailure n G) (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : supp (L ∪ R ∪ links r u v a b) ⊆ supp G \ X)
    (inc : L ∪ R ∪ links r u v a b ⊆ del G X ∪ {e,f}) : Maps G := by
  obtain ⟨H,p,q,j,s,x,y,arm,free,names,eq⟩ := tail
  let S := L ∪ R ∪ links r u v a b
  let Y := [x,y,u,v]
  have ls : L ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have rs : R ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hl : H ⊆ L := eq ▸ (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs := hl.trans ls
  have sq : Seven.square s x y u v ⊆ L := eq ▸ Finset.subset_union_right
  have middles : links j p q x y ⊆ L := eq ▸ (Finset.subset_union_right.trans Finset.subset_union_left)
  have dis : Disjoint (supp H) (supp R) := sep.mono_left (supp_mono hl)
  have share {d : ℕ × ℕ} (left : d ∈ H) (right : d ∈ R) : False :=
    Finset.disjoint_left.1 dis (fst_mem_supp left) (fst_mem_supp right)
  have markH := arm.marked failure.graph sub large ((supp_mono hs).trans old) (hs.trans inc)
  have markR := right.marked failure.graph sub large ((supp_mono rs).trans old) (rs.trans inc)
  have marks : (e ∈ H ∧ f ∈ R) ∨ (f ∈ H ∧ e ∈ R) := by
    rcases markH with eh | fh <;> rcases markR with er | fr
    · exact (share eh er).elim
    · exact Or.inl ⟨eh,fr⟩
    · exact Or.inr ⟨fh,er⟩
    · exact (share fh fr).elim
  have prior {d : ℕ × ℕ} (hd : d ∈ S) (ne : d≠e) (nf : d≠f) : d ∈ G := by
    obtain old | added := Finset.mem_union.1 (inc hd)
    · exact del_subset old
    · simp only [Finset.mem_insert,Finset.mem_singleton] at added
      exact (added.elim ne nf).elim
  have freshH {z} (mem : z ∈ supp H) : z ∉ Y := fun h => free z h mem
  have onSquare {z} : z ∈ Y ↔ z ∈ supp (Seven.square s x y u v) := by simp [Y,square_sites]
  have freshR {z} (mem : z ∈ supp R) : z ∉ Y :=
    fun h => Finset.disjoint_left.1 sep (supp_mono sq (onSquare.1 h)) mem
  have safe {d : ℕ × ℕ} (hd : d ∈ S) (cross : d.1 ∈ Y ∨ d.2 ∈ Y) : d ∈ G := by
    have noH (h : d ∈ H) := cross.elim (freshH (fst_mem_supp h)) (freshH (snd_mem_supp h))
    have noR (h : d ∈ R) := cross.elim (freshR (fst_mem_supp h)) (freshR (snd_mem_supp h))
    apply prior hd
    · rintro rfl
      exact marks.elim (fun m => noH m.1) (fun m => noR m.2)
    · rintro rfl
      exact marks.elim (fun m => noR m.2) (fun m => noH m.1)
  have safeSquare : Seven.square s x y u v ⊆ G :=
    fun d hd => safe (ls (sq hd)) (Or.inl (onSquare.2 (fst_mem_supp hd)))
  have safeLeft : links j p q x y ⊆ G :=
    fun d hd => safe (ls (middles hd)) (link_hits j (Or.inr (by simp [Y])) hd)
  have safeRight : links r u v a b ⊆ G :=
    fun d hd => safe (Finset.mem_union_right _ hd) (link_hits r (Or.inl (by simp [Y])) hd)
  have common : ∃ z ∈ supp H, Nb G p z ∧ Nb G q z := by
    have fromErase {d : ℕ × ℕ} (keep : H.erase d ⊆ G) : ∃ z ∈ supp H, Nb G p z ∧ Nb G q z := by
      obtain ⟨z,pz,qz⟩ := arm.common_erase d
      exact ⟨z,supp_mono (Finset.erase_subset _ _) pz.right_mem,pz.mono keep,qz.mono keep⟩
    rcases marks with ⟨eh,fr⟩ | ⟨fh,er⟩
    · apply fromErase (d:=e)
      intro d h
      obtain ⟨ne,hd⟩ := Finset.mem_erase.1 h
      exact prior (hs hd) ne fun de => share hd (de ▸ fr)
    · apply fromErase (d:=f)
      intro d h
      obtain ⟨nf,hd⟩ := Finset.mem_erase.1 h
      exact prior (hs hd) (fun de => share hd (de ▸ er)) nf
  obtain ⟨z,zh,az,bz⟩ := common
  apply InnerSquare.joined failure smaller sound s j r names _ safeSquare safeLeft safeRight az bz
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact freshH arm.sites.1
  · exact freshH arm.sites.2
  · exact freshR right.sites.1
  · exact freshR right.sites.2
  · exact freshH zh

theorem Paired.maps_or_short {n G X S} {e f : ℕ × ℕ} (pair : Paired S)
    (failure : CoreFailure n G) (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) (old : supp S ⊆ supp G \ X)
    (inc : S ⊆ del G X ∪ {e,f}) : Maps G ∨ ShortPair S := by
  obtain ⟨L,R,u,v,a,b,r,left,right,sep,eq⟩ := pair
  subst S
  rcases left.last with cap | tail
  · rcases right.last with cap' | tail
    · exact Or.inr ⟨L,R,u,v,a,b,r,cap,cap',sep,rfl⟩
    · have rev : R ∪ L ∪ links (!r) a b u v = L ∪ R ∪ links r u v a b := by
        rw [Finset.union_comm R L]
        cases r <;> rfl
      exact Or.inl (tail.joined (!r) left sep.symm failure smaller sound sub large (rev ▸ old) (rev ▸ inc))
  · exact Or.inl (tail.joined r right sep failure smaller sound sub large old inc)

end Seven.SquareChain
