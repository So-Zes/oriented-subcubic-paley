module

public import Draft.Core.PentTrackRequest
public import Draft.Core.TreeReversal

@[expose] public section

/-!
# A run arc and a mark cannot be opposite

One of the two routes starting at the single mark avoids the opposite
run site. Reflecting the directed pentagon, when needed, puts that route
in the orientation used in the eight certified table rows.
-/

namespace Seven

open AlternatingPath OppositeMarks

namespace OppositeMark

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 5 → ℕ} {n : ℕ}

theorem forward {mid : List ℕ} (data : OppositeMark G K v p) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (pent : PentagonBlocks G) (ctx : TreeContext G K) (clean : NoGoodRun G K)
    (nonempty : mid ≠ []) (route : TreeRoute G K (p 4 :: (mid ++ [p 1])))
    (avoid : p 2 ∉ p 4 :: (mid ++ [p 1])) : False := by
  let nodes := p 4 :: (mid ++ [p 1])
  let site := routeEntry nodes
  let d := mid.length+1
  have long : 2 ≤ d := by have := List.length_pos_iff.2 nonempty; dsimp [d]; omega
  obtain ⟨index,first,last,mem⟩ := route.index ctx.oriented ctx.cubic
  obtain ⟨rim,qout,rout⟩ := data.outside clean ctx failure.subcubic
  obtain ⟨sink,_,source⟩ := data.pure ctx girth pent
  obtain ⟨port,stars⟩ := index.ports ctx.oriented ctx.cubic (by omega) (rim 4) (rim 1)
    (first.symm ▸ (data.pentagon.star 4).nb₃.symm) (last.symm ▸ (data.pentagon.star 1).nb₃.symm)
  let s := dir G (p 4) (v 4)
  let q := dir G (v 0) (p 0)
  let r := dir G (v 3) (p 3)
  have rays (i : Fin 5) : SArc G (pentSign s q r i) (v i) (p i) := by
    obtain ⟨a,b⟩ := data.run.site_directions clean
    fin_cases i
    · exact sarc_dir (data.pentagon.star 0).nb₃
    · exact sarc_true.2 a
    · exact sarc_false.2 b
    · exact sarc_dir (data.pentagon.star 3).nb₃
    · exact (sarc_dir (data.pentagon.star 4).nb₃.symm).symm
  have T : PentTrack G K v p d site port s q r := ⟨data.pentagon,index,stars,first,last,long,rim,qout,rout,
    fun i hi eq => avoid (eq ▸ mem i hi),source,sink,rays⟩
  exact failure.bad (T.maps failure theoremS ends girth sep)

/-- Reflection interchanges the two run arms and fixes the single mark. -/
def reflect : Fin 5 → Fin 5 := ![3,2,1,0,4]

private theorem reflected : Function.Injective reflect ∧
    ∀ i : Fin 5, reflect (i+1) = reflect i + 4 ∧ reflect (i+4) = reflect i + 1 := by
  decide +kernel

theorem reversed (data : OppositeMark G K v p) : OppositeMark (rev G) K (v ∘ reflect) (p ∘ reflect) := by
  refine ⟨⟨data.pentagon.injective.comp reflected.1,?_,?_⟩,data.run.reversed,data.singleIn,data.singleOut⟩
  · intro i
    apply mem_rev'.2
    change (v (reflect (i+1)),v (reflect i)) ∈ G
    rw [(reflected.2 i).1]
    exact data.pentagon.back _
  · intro i
    obtain ⟨before,after⟩ := reflected.2 i
    change Star (rev G) (v (reflect i)) (v (reflect (i+4))) (v (reflect (i+1))) (p (reflect i))
    rw [before,after]
    have star := (data.pentagon.star (reflect i)).swap₁
    exact ⟨star.ab,star.ac,star.bc,fun w => nb_rev.trans (star.nb w)⟩

/-- Lemma 11.2, on the actual original graph and physical marks. -/
theorem impossible (data : OppositeMark G K v p) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (pent : PentagonBlocks G) (ctx : TreeContext G K) (clean : NoGoodRun G K) : False := by
  rcases data.routes failure theoremS ends girth sep ctx with ⟨mid,ne,route,avoid⟩ | ⟨mid,ne,route,avoid⟩
  · exact data.forward failure theoremS ends girth sep pent ctx clean ne route avoid
  · exact data.reversed.forward failure.reversed theoremS ends (girth5_rev.2 girth) sep.reversed pent.reversed
      ctx.reversed clean.reversed ne route.graph_rev avoid

end OppositeMark
end Seven
