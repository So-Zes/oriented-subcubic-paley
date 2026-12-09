module

public import Draft.Core.ChainPinCounts

@[expose] public section

/-! # A gamma cap is absent from every tight two-cap gate row

The axial edge joins the source of the directed diamond to its sink.
Neither aligned common neighbour can occur there. Thus every marked
edge of the diamond is effective and every run contributes one
additional unit, giving at least four units in total.
-/

namespace Seven.GammaPins

open Finset

variable {G C E : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

def Gamma (T : CapFrame E) := T.long=false ∧ (T.x,T.a) ∈ E ∧ (T.x,T.b) ∈ E ∧
  (T.a,T.y) ∈ E ∧ (T.b,T.y) ∈ E ∧ (T.x,T.y) ∈ E

theorem axial (T : CapFrame E) (pattern : Gamma T) (sub : E ⊆ C) (o : Oriented C) (d : Subcubic C) :
    ¬DoubleAligned C T.x T.y := by
  obtain ⟨flag,xa,xb,ay,by',xy⟩ := pattern
  obtain ⟨sx,sy⟩ := T.hubs sub o d
  have source {z : ℕ} (zx : (z,T.x) ∈ C) : False := by
    rcases (sx.nb z).1 (Nb.of_mem' zx) with e | e | e
    · exact o _ _ (sub xa) (e ▸ zx)
    · exact o _ _ (sub xb) (e ▸ zx)
    · have eq : z=T.y := by simpa [CapFrame.tail,flag] using e
      exact o _ _ (sub xy) (eq ▸ zx)
  have sink {z : ℕ} (yz : (T.y,z) ∈ C) : False := by
    rcases (sy.nb z).1 (Nb.of_mem yz) with e | e | e
    · exact o _ _ (sub ay) (e ▸ yz)
    · exact o _ _ (sub by') (e ▸ yz)
    · have eq : z=T.x := by simpa [CapFrame.tail',flag] using e
      exact o _ _ (sub xy) (eq ▸ yz)
  rintro ⟨z,_,_,one,_⟩
  exact one.elim (fun h => sink h.2) (fun h => source h.1)

private def lifted (w : Fin 6 → Fin 3) : Finset (Fin 6) := univ.filter fun i => i.val<5 ∧ 0<(w i).val
private def runs (w : Fin 6 → Fin 3) : Finset (Fin 6) := univ.filter fun i => i.val<5 ∧ (w i).val=2

private theorem diamond_weights : ∀ a b c d e f : Fin 3,
    Theta.Compatible (1+a.val+b.val) (1+c.val+d.val) e.val →
    4≤(lifted ![a,b,c,d,e,f]).card+(runs ![a,b,c,d,e,f]).card := by decide +kernel

theorem lower (T : CapFrame E) (pattern : Gamma T) (sub : E ⊆ C) (shore : C ⊆ F.graph) (o : Oriented G)
    (d : Subcubic C) (legal : Oriented F.graph) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (open' : T.Exposed C) (keep : LegMove → Bool) (test : F.PinTest keep C E) :
    4≤(F.effectiveOn keep C E).card+(F.runOn E).card := by
  classical
  let W := T.cost o legal
  have frame : ![W 0,W 1,W 2,W 3,W 4,W 5]=W := by funext i; fin_cases i <;> rfl
  have possible := T.compatible (sub.trans shore) o legal girth sep
  have count := diamond_weights (W 0) (W 1) (W 2) (W 3) (W 4) (W 5)
    (by simpa only [Theta.lastLength,pattern.1,Bool.false_eq_true,ite_false] using possible)
  rw [frame] at count
  have on {i : Fin 6} (pre : i.val<5) : T.active i := Or.inl (fun h => by subst i; contradiction)
  have one : (lifted W).card ≤ (F.effectiveOn keep C E).card := by
    apply T.count_moves (fun _ hi => on (mem_filter.1 hi).2.1)
    intro i hi
    obtain ⟨pre,pos⟩ := (mem_filter.1 hi).2
    obtain ⟨m,hm,hit,width⟩ := T.positive_move o legal (sub.trans shore) (on pre) pos
    have mE := MoveFamily.key_on hm (sub.trans shore) legal (T.edge_present i (on pre)) hit
    have good := test m hm mE (by
      intro single
      have notRun := fun eq => width.1 eq single
      have clear : ¬DoubleAligned C (T.edge i).1 (T.edge i).2 := by
        by_cases first : i.val<4
        · have counted : i ∈ T.keys o legal := by
            apply mem_filter.2
            refine ⟨mem_univ _,?_⟩
            change Theta.countedAt T.long W i = true
            simp [Theta.countedAt,Theta.countsSlot,first,pos]
          exact T.key_clear o legal counted notRun sub (legal.mono shore) d open'
        · have ix : i=4 := Fin.ext (by omega)
          simpa [ix,CapFrame.edge,pattern.1] using axial T pattern sub (legal.mono shore) d
      rcases hit with eq | eq
      · simpa only [eq] using clear
      · exact fun aligned => clear (by simpa only [eq] using aligned.symm))
    exact ⟨m,mem_filter.2 ⟨hm,mE,good⟩,hit⟩
  have two : (runs W).card ≤ (F.runOn E).card := by
    apply T.count_moves (fun _ hi => on (mem_filter.1 hi).2.1)
    intro i hi
    obtain ⟨pre,len⟩ := (mem_filter.1 hi).2
    obtain ⟨m,hm,hit,width⟩ := T.positive_move o legal (sub.trans shore) (on pre) (by change 0<(W i).val; omega)
    have mE := MoveFamily.key_on hm (sub.trans shore) legal (T.edge_present i (on pre)) hit
    exact ⟨m,mem_filter.2 ⟨hm,mE,width.1 len⟩,hit⟩
  omega

/-- The numbered diamond has the indicated axial orientation. -/
abbrev frame (g : Fin 5 → ℕ) (inj : Function.Injective g) := Bounded.Cap.diamond.frame g inj

theorem frame_gamma (g : Fin 5 → ℕ) (inj : Function.Injective g) : Gamma (frame g inj) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  all_goals exact map_mem_ren (by decide)

theorem not_diamond (g : Fin 5 → ℕ) (inj : Function.Injective g) (eq : E=ren g Bounded.Cap.diamond.arcs)
    (ports : SquareChain.Attached C E (g 0) (g 1)) (sub : E ⊆ C) (shore : C ⊆ F.graph)
    (o : Oriented G) (d : Subcubic C) (legal : Oriented F.graph) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (keep : LegMove → Bool) (test : F.PinTest keep C E)
    (tight : (F.effectiveOn keep C E).card + (F.runOn E).card=3) : False := by
  subst E
  have high := lower (frame g inj) (frame_gamma g inj) sub shore o d legal girth sep ports keep test
  omega

end Seven.GammaPins
