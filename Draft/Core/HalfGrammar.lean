module

public import Draft.Core.HalfLayers

@[expose] public section

/-!
# Single-edge criticality of the forcing chains

The intact half realizes equal terminals, or all terminal pairs of one
arc direction. Erasing one arbitrary arc frees both terminals. Gluing
the punctured half to the other half then colours a punctured obstruction.
-/

namespace Seven.HalfProfiles

open Finset

def Live (k : Bool) (A : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  if k then Supports A x y .equal else ∃ s, Supports A x y (.arc s)

/-- The relation realized by every intact half and by each puncture. -/
theorem force_profiles {k : Bool} {A : Finset (ℕ × ℕ)} {x y : ℕ} (h : Forces k A x y) :
    Live k A x y ∧ ∀ e ∈ A, Supports (A.erase e) x y .free := by
  induction h with
  | @alpha x y xy =>
    let m := max x y
    have xle : x ≤ m := le_max_left _ _
    have yle : y ≤ m := le_max_right _ _
    have inj : Function.Injective (quad (m+1) (m+2) x y) := by
      have ax : m+1≠x := by omega
      have ay : m+1≠y := by omega
      have bx : m+2≠x := by omega
      have by' : m+2≠y := by omega
      apply quad_inj
      simp [ax,ay,bx,by',xy]
    obtain ⟨full,cut⟩ := Cell.alpha.seed_all _ inj
    rw [stamp_alpha] at full cut
    exact ⟨⟨true,full⟩,cut⟩
  | @beta x y z h =>
    let m := max z (max x y)
    have zx : z ≤ m := le_max_left _ _
    have xx : x ≤ m := (le_max_left x y).trans (le_max_right _ _)
    have yy : y ≤ m := (le_max_right x y).trans (le_max_right _ _)
    have inj : Function.Injective (quad z (m+1) x y) := by
      have rot : [z,x,y].Nodup := (List.perm_append_comm (l₁ := [x,y]) (l₂ := [z])).nodup_iff.1 h
      have nz : m+1≠z := by omega
      have nx : m+1≠x := by omega
      have ny : m+1≠y := by omega
      have fresh : m+1 ∉ [z,x,y] := by simp [nz,nx,ny]
      have join : ((m+1) :: z :: [x,y]).Nodup := List.nodup_cons.2 ⟨fresh,rot⟩
      apply quad_inj
      exact (List.Perm.swap z (m+1) [x,y]).nodup_iff.1 join
    obtain ⟨full,cut⟩ := Cell.beta.seed_all _ inj
    rw [stamp_beta] at full cut
    exact ⟨⟨true,full⟩,cut⟩
  | @gamma x y s t h =>
    have inj : Function.Injective (quad s t x y) := by
      apply quad_inj
      exact (List.perm_append_comm (l₁ := [x,y]) (l₂ := [s,t])).nodup_iff.1 h
    obtain ⟨full,cut⟩ := Cell.gamma.seed_all _ inj
    rw [stamp_gamma] at full cut
    exact ⟨full,cut⟩
  | @square s A a b x y child hx hy xy ih =>
    obtain ⟨⟨t,live⟩,cut⟩ := ih
    have inj := fresh_quad child hx hy xy
    obtain ⟨full,punctured⟩ := (Cell.square s t).attach_all (.freeSquare s)
      (by cases s <;> rfl) rfl rfl _ inj A hx hy live cut
    rw [stamp_square] at full punctured
    exact ⟨full,punctured⟩
  | @join A a b x y child hx hy xy ih =>
    have inj := fresh_quad child hx hy xy
    obtain ⟨full,punctured⟩ := Cell.join.attach_all .freeJoin rfl rfl rfl _ inj A hx hy ih.1 ih.2
    rw [stamp_join] at full punctured
    exact ⟨⟨true,full⟩,punctured⟩
  | @swap k A x y child ih =>
    refine ⟨?_, fun e he => (ih.2 e he).swap_free⟩
    cases k
    · obtain ⟨s,live⟩ := ih.1
      refine ⟨!s, ?_⟩
      intro a b opposite
      obtain ⟨f,map,l,r⟩ := live b a (incident_not.1 opposite)
      exact ⟨f,map,r,l⟩
    · intro a b eq
      obtain ⟨f,map,l,r⟩ := ih.1 b a (show b = a from eq.symm)
      exact ⟨f,map,r,l⟩

theorem live_maps {k : Bool} {A : Finset (ℕ × ℕ)} {x y : ℕ} (live : Live k A x y) : Maps A := by
  cases k
  · obtain ⟨s,h⟩ := live
    obtain ⟨c,edge⟩ := exists_next s 0
    obtain ⟨f,m,_,_⟩ := h 0 c edge
    exact ⟨f,m⟩
  · obtain ⟨f,m,_,_⟩ := live 0 0 rfl
    exact ⟨f,m⟩

/-- Under the fixed constructors, every proper single arc deletion of an
obstruction chain admits a map, independent of an order bound. -/
theorem chain_erase_maps {A B : Finset (ℕ × ℕ)} {x y : ℕ}
    (left : Forces false A x y) (right : Forces true B x y) (cut : supp A ∩ supp B = {x,y})
    {e : ℕ × ℕ} (he : e ∈ A ∪ B) : Maps ((A ∪ B).erase e) := by
  obtain ⟨l,ld⟩ := force_profiles left
  obtain ⟨r,rd⟩ := force_profiles right
  have ports (z : ℕ) (ha : z ∈ supp A) (hb : z ∈ supp B) : z = x ∨ z = y := by
    have both := mem_inter.2 ⟨ha,hb⟩
    rwa [cut,mem_insert,mem_singleton] at both
  rcases mem_union.1 he with ha | hb
  · have col := maps_union_free (ld e ha) (live_maps r) fun z az bz =>
      ports z (supp_mono (erase_subset _ _) az) bz
    apply col.mono
    intro arc hArc
    obtain ⟨ne,arc⟩ := mem_erase.1 hArc
    exact (mem_union.1 arc).elim (fun h => mem_union_left _ (mem_erase.2 ⟨ne,h⟩)) (mem_union_right _)
  · have col := maps_union_free (rd e hb) (live_maps l) fun z bz az =>
      ports z az (supp_mono (erase_subset _ _) bz)
    apply col.mono
    intro arc hArc
    obtain ⟨ne,arc⟩ := mem_erase.1 hArc
    exact (mem_union.1 arc).elim (mem_union_right _)
      (fun h => mem_union_left _ (mem_erase.2 ⟨ne,h⟩))

end Seven.HalfProfiles
