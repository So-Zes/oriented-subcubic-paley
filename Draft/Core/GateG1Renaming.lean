module

public import Draft.Core.GateStarReversal

@[expose] public section

/-! # Reading a complete canonical G1 row in a different printed vertex and port order -/

namespace Seven.GateTable

structure GateRenaming where
  vertices : List ℕ
  slots : List ℕ
  inverse : List ℕ

namespace GateRenaming

def sourceRule (N : GateRenaming) : Rule → Rule
  | .direct x y => .direct (N.vertices.getD x 0) (N.vertices.getD y 0)
  | .port k x y j => .port k (N.vertices.getD x 0) (N.vertices.getD y 0) (N.slots.getD j 0)

def returns (N : GateRenaming) : Rule → Bool
  | .direct .. => true
  | .port _ _ _ j => N.inverse.getD (N.slots.getD j 0) 0==j

def valid (N : GateRenaming) (src dst : List Rule) : Bool :=
  dst.all fun r => decide (N.sourceRule r ∈ src) && N.returns r

def sourceOutside (N : GateRenaming) (O : Outside) : Outside :=
  ⟨fun j => O.toward (N.inverse.getD j 0),fun j => O.first (N.inverse.getD j 0),
    fun j => O.last (N.inverse.getD j 0)⟩

theorem restore (N : GateRenaming) {r : Rule} {f : ℕ → Fin 7} {O : Outside} (back : N.returns r=true)
    (fit : (N.sourceRule r).Fits f (N.sourceOutside O)) : r.Fits (fun i => f (N.vertices.getD i 0)) O := by
  cases r with
  | direct x y => exact fit
  | port k x y j =>
    have eq : N.inverse.getD (N.slots.getD j 0) 0=j := beq_iff_eq.1 back
    cases k <;> simpa only [sourceRule,Rule.Fits,Kind.Fits,sourceOutside,eq] using fit

end GateRenaming

/-- A translation changes the choice of normalized exterior vertex. -/
theorem Covers.every_outside {ks : List Kind} {rs : List Rule} (cover : Covers ks rs []) (O : Outside) :
    ∃ f : ℕ → Fin 7, ∀ r ∈ rs, r.Fits f O := by
  obtain ⟨f,fit⟩ := cover (GateStar.shifted O (O.first 0)) (by simp [GateStar.shifted]) (by simp)
  exact ⟨fun i => f i+O.first 0,fun r hr => GateStar.shift_fit (fit r hr)⟩

theorem Covers.renamed_full {ks kt : List Kind} {src dst : List Rule} (cover : Covers ks src [])
    (N : GateRenaming) (valid : N.valid src dst=true) : Covers kt dst [] := by
  intro O _ _
  obtain ⟨f,fit⟩ := cover.every_outside (N.sourceOutside O)
  refine ⟨fun i => f (N.vertices.getD i 0),?_⟩
  intro r hr
  obtain ⟨member,back⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 valid r hr)
  exact N.restore back (fit _ (of_decide_eq_true member))

theorem Covers.unturned_full {ks : List Kind} {rs : List Rule} (cover : Covers ks (rs.map Rule.turned) [])
    (tags : rs.all (Rule.tagged ks)=true) : Covers ks rs [] := by
  intro O _ _
  obtain ⟨f,fit⟩ := cover.every_outside (O.turned ks)
  refine ⟨fun i => -f i,?_⟩
  intro r hr
  have tag := (r.turned_tag ks).trans (List.all_eq_true.1 tags r hr)
  have hit := fit r.turned (List.mem_map_of_mem (f:=Rule.turned) hr)
  simpa only [Rule.turned_twice] using (Rule.turned_fit (O:=O) tag hit)

end Seven.GateTable
