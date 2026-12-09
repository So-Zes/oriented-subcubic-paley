module

public import Draft.Core.TwoOpenWords
public import Draft.Core.WordNormalization

@[expose] public section

/-! # Closing two spanning runs on an actual signed word -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.TwoOpen

open Finset PathWord

theorem transfer [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {W : OpenWord} {f : ℕ → Colour} {g : Family} (b : isE g=false)
    {x : ℕ} {t : Bool} {rest : List (ℕ × Bool)} {ls : List OneOpen.Letter}
    (path : W.path=(x,t)::rest) (legal : OneOpen.Legal false ls) {r s : Colour}
    (rOut : paley r 0) (sOut : paley s (origin g))
    (placed : ∀ j k y z, paley (OneOpen.arm (first j)) y → paley y r → paley k y →
      paley (origin g+OneOpen.arm (second j)) z → paley z s → paley k z →
        ∃ h : ℕ → Colour, (∀ i, i ∉ W.openArms → h i=f i) ∧ QMap W.links h ∧
          row true (OneOpen.arm (first j)) ∩ row true (origin g+OneOpen.arm (second j)) ⊆ W.palette h x ∧
          OneOpen.Reads (W.palette h) t rest ls ∧ k ∈ W.palette h W.last) : W.Success f := by
  obtain ⟨_,state⟩ := scan_covered b (start_covered b t) ls legal
  obtain ⟨j,k,y,z,inFront,ay,yr,ky,bz,zs,kz⟩ := close_two b state rOut sOut
  obtain ⟨h,kept,links,admissible,reads,finish⟩ := placed j k y z ay yr ky bz zs kz
  refine ⟨h,kept,links,k,mem_inter.2 ⟨?_,finish⟩⟩
  rw [path,OpenWord.front]
  apply propagate reads (start (origin g) t) j _ _ inFront
  intro c hc
  obtain ⟨v,arms,edge⟩ := mem_spread.1 hc
  exact mem_spread.2 ⟨v,mem_inter.2 ⟨mem_univ _,admissible arms⟩,edge⟩

end Seven.TwoOpen

namespace Seven.PathWord.ColourChange

theorem two_starts (x y : Colour) (s : Bool) : ∃ Y : ColourChange, ∃ g : TwoOpen.Family,
    Y.sign s=true ∧ TwoOpen.isE g=false ∧
      ((Y.labels x=0 ∧ Y.labels y=TwoOpen.origin g) ∨ (Y.labels y=0 ∧ Y.labels x=TwoOpen.origin g)) := by
  let X := if s then ofAut id aut_id else negate
  have init : X.sign s=true := by cases s <;> rfl
  obtain ⟨σ,h,choice⟩ := pair_normalization (X.labels x) (X.labels y)
  let Y := X.compose (ofAut σ h)
  have sg : Y.sign s=true := by
    have eq : Y.sign s=X.sign s := by cases e : X.flip <;> simp only [Y,compose,ofAut,sign,e] <;> rfl
    exact eq.trans init
  rcases choice with ⟨q,zero | one⟩ | ⟨r,one⟩
  · exact ⟨Y,0,sg,rfl,Or.inl ⟨q,zero⟩⟩
  · exact ⟨Y,1,sg,rfl,Or.inl ⟨q,one⟩⟩
  · exact ⟨Y,1,sg,rfl,Or.inr ⟨r,one⟩⟩

end Seven.PathWord.ColourChange
