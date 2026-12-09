module

public import Draft.Core.GateSkeleton
public import Draft.Core.LegMove

@[expose] public section

/-!
# Placing the numbered vertices of a gate in its original graph

A cell takes its optional physical move from the fibre above the numbered
arc. Its private vertex names include the whole arc, so disjointness of
the move arms proves injectivity on the subdivided graph.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

noncomputable def atEdge (e : ℕ × ℕ) : Option LegMove := by
  classical
  exact if exists' : ∃ m ∈ F.moves, m.old=e then some exists'.choose else none

theorem atEdge_some {e : ℕ × ℕ} {m : LegMove} (on : F.atEdge e = some m) :
    m ∈ F.moves ∧ m.old=e := by
  classical
  unfold atEdge at on
  split at on
  · rename_i h
    cases on
    exact h.choose_spec
  · contradiction

theorem atEdge_none {e : ℕ × ℕ} (on : F.atEdge e = none) (edge : e ∈ F.graph) : e ∈ G := by
  rcases mem_union.1 edge with kept | moved
  · exact del_subset kept
  · obtain ⟨m,hm,key⟩ := mem_image.1 moved
    have yes : ∃ t ∈ F.moves, t.old=e := ⟨m,hm,key⟩
    simp [atEdge,yes] at on

end Seven.MoveFamily

namespace Seven.GateTable

open Finset

variable {V : Type*} [DecidableEq V] {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (φ : V → ℕ)

noncomputable def mode (e : V × V) : Mode :=
  match F.atEdge (φ e.1,φ e.2) with
  | none => .direct
  | some m => if m.first=m.last then .mark else .run

noncomputable def placement : Vertex V → ℕ
  | .inl v => φ v
  | .inr (e,s) =>
    match F.atEdge (φ e.1,φ e.2) with
    | none => 0
    | some m => if s then m.last else m.first

variable {A : Finset (V × V)}

theorem placed_edges (sub : ren φ A ⊆ F.graph) (arc : Vertex V × Vertex V)
    (ha : arc ∈ skeleton A (mode F φ)) : (placement F φ arc.1,placement F φ arc.2) ∈ G := by
  obtain ⟨e,he,part⟩ := mem_biUnion.1 ha
  cases found : F.atEdge (φ e.1,φ e.2) with
  | none =>
    have old := F.atEdge_none found (sub (map_mem_ren (g := φ) he))
    obtain rfl : arc = (Sum.inl e.1,Sum.inl e.2) := by
      simpa only [mode,found,links,mem_singleton] using part
    exact old
  | some m =>
    obtain ⟨hm,key⟩ := F.atEdge_some found
    have h := F.valid m hm
    have left := congrArg Prod.snd key
    have right := congrArg Prod.fst key
    change m.left=φ e.2 at left
    change m.right=φ e.1 at right
    by_cases same : m.first=m.last
    · simp only [mode,found,ite_eq_left same,links,mem_insert,mem_singleton] at part
      rcases part with rfl | rfl
      · simpa [placement,found,left] using h.incoming
      · simpa [placement,found,right,same] using h.outgoing
    · obtain ⟨paired,_,_⟩ := h.shape.resolve_left (fun arm => same arm.1)
      simp only [mode,found,ite_eq_right same,links,mem_insert,mem_singleton] at part
      rcases part with rfl | rfl | rfl
      · simpa [placement,found,left] using h.incoming
      · simpa [placement,found] using paired.middle
      · simpa [placement,found,right] using h.outgoing

private theorem placed_arm {e : V × V} {b : Bool} (h : Sum.inr (e,b) ∈ supp (skeleton A (mode F φ))) :
    ∃ m ∈ F.moves, m.old=(φ e.1,φ e.2) ∧
      placement F φ (.inr (e,b))=(if b then m.last else m.first) ∧
      (b=true → m.first≠m.last) ∧ placement F φ (.inr (e,b)) ∈ m.arms := by
  obtain ⟨_,notOld,paired⟩ := arm_support h
  cases found : F.atEdge (φ e.1,φ e.2) with
  | none => exact (notOld (by simp [mode,found])).elim
  | some m =>
    obtain ⟨mem,key⟩ := F.atEdge_some found
    refine ⟨m,mem,key,by simp [placement,found],?_,?_⟩
    · intro on same
      simpa [mode,found,same] using paired on
    · cases b <;> simp [placement,found,LegMove.arms]

theorem placement_inj (sub : ren φ A ⊆ F.graph) (inj : Set.InjOn φ ↑(supp A)) :
    Set.InjOn (placement F φ) ↑(supp (skeleton A (mode F φ))) := by
  have out {v : V} (hc : Sum.inl v ∈ supp (skeleton A (mode F φ))) : φ v ∉ X := by
    have mapped : φ v ∈ supp (ren φ A) := by
      rw [supp_ren]
      exact mem_image_of_mem φ (centre_support hc)
    exact (mem_sdiff.1 (F.support (supp_mono sub mapped))).2
  have armIn {e : V × V} {b : Bool} (h : Sum.inr (e,b) ∈ supp (skeleton A (mode F φ))) :
      placement F φ (.inr (e,b)) ∈ X := by
    obtain ⟨m,hm,_,_,_,arm⟩ := placed_arm F φ h
    exact (F.valid m hm).removed arm
  rintro (x | ⟨e,a⟩) hx (y | ⟨f,b⟩) hy eq
  · exact congrArg Sum.inl (inj (centre_support hx) (centre_support hy) eq)
  · change φ x = placement F φ (.inr (f,b)) at eq
    exact (out hx (eq.symm ▸ armIn hy)).elim
  · change placement F φ (.inr (e,a)) = φ y at eq
    exact (out hy (eq ▸ armIn hx)).elim
  · obtain ⟨m,hm,key,placed,split,arm⟩ := placed_arm F φ hx
    obtain ⟨n,hn,key',placed',split',arm'⟩ := placed_arm F φ hy
    obtain rfl := F.private_arms m hm n hn _ arm (eq.symm ▸ arm')
    have ee := (arm_support hx).1
    have ff := (arm_support hy).1
    have same := Prod.mk.inj (key.symm.trans key')
    obtain rfl : e=f := Prod.ext (inj (fst_mem_supp ee) (fst_mem_supp ff) same.1)
      (inj (snd_mem_supp ee) (snd_mem_supp ff) same.2)
    cases a <;> cases b <;> simp_all

/-- The only legal marked templates on the small core are precisely those
whose numbered inner graphs pass the two original structural conditions. -/
theorem placement_legal (sub : ren φ A ⊆ F.graph) (inj : Set.InjOn φ ↑(supp A)) (girth : Girth5 G)
    (sep : NoSharedPentagon G) : Girth5 (skeleton A (mode F φ)) ∧ NoSharedPentagon (skeleton A (mode F φ)) := by
  have placed := placed_edges F φ sub
  have injective := placement_inj F φ sub inj
  exact ⟨pull_girth placed injective girth,pull_separation placed injective sep⟩

end Seven.GateTable
