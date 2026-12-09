module

public import Draft.Core.RunUniqueness
public import Draft.Core.SmallModels
public import Draft.Core.EndRobust

@[expose] public section

/-!
# The unique obstruction to mapping a pair of detours

Two disjoint robust ends cannot survive inside a graph obtained from a
girth-five shore by adding just two arcs. The other obstructions have a
finite model. The replacement paths actually occur in the original graph,
so its pentagon condition excludes every model except the β₁β square.
-/

namespace Seven
namespace RunTable

open PairTable

variable {G S : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f : ℕ × ℕ} {h : Fin 4 → ℕ}

/-- A small obstruction with both added arcs belongs to the unique surviving
form of the two-detour check. -/
theorem Detours.model_beta (paths : Detours G X e f h) (girth : Girth5 G) (sep : NoSharedPentagon G)
    {l : List Edge} (shape : Shape l) {g : Fin 8 → ℕ} (inj : Set.InjOn g ↑(supp l.toFinset))
    (sub : arcsOf g l ⊆ insert e (insert f (del G X))) (he : e ∈ arcsOf g l) (hf : f ∈ arcsOf g l)
    (ne : e ≠ f) : BetaSquare (del G X) e f := by
  obtain ⟨p,hp,rfl⟩ := mem_copy.1 he
  obtain ⟨q,hq,rfl⟩ := mem_copy.1 hf
  have distinct : p ≠ q := by rintro rfl; exact ne rfl
  have send := sends_trim inj hp hq sub
  have orig : Sends g l.toFinset (arcsOf g l) := fun t ht => mem_copy.2 ⟨t, List.mem_toFinset.1 ht, rfl⟩
  have outside (i : Fin 8) (hi : i ∈ supp l.toFinset) : g i ∉ X := by
    obtain ⟨j, m⟩ := mem_supp.1 hi
    exact (Finset.mem_sdiff.1 (paths.support (supp_mono sub (orig.nb m).left_mem))).2
  have le : (trim l p q).toFinset ⊆ l.toFinset := by
    rw [trim_eq]
    exact (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have smaller_inj : Set.InjOn g ↑(supp (trim l p q).toFinset) := inj.mono (by exact_mod_cast supp_mono le)
  have short := send.pull_girth smaller_inj (girth.del X)
  have lift := no_shared_expand sep (fun ed hm => List.mem_toFinset.1 (le (List.mem_toFinset.2 hm)))
    hp hq inj (fun ed hm => del_subset (send ed hm)) paths.inj
    (fun i hi j eq => outside i hi (eq.symm ▸ paths.inside j)) paths.first paths.second
  obtain sh | conflict | beta := runCheck_sound (shape_checked shape) hp hq distinct
  · exact False.elim (sh short)
  · exact False.elim (conflict lift)
  · exact beta.send send smaller_inj

/-- This includes touching requests; the beta-square conclusion itself
forces their four endpoints to be distinct. -/
theorem Detours.obstruction_beta (paths : Detours G X e f h) (ends : ShortAfterErase)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (sub : S ⊆ insert e (insert f (del G X)))
    (ob : Obstruction S) : BetaSquare (del G X) e f := by
  have one := free_insert_of_girth ends (girth.del X)
  have needed {p q : ℕ × ℕ} (i : S ⊆ insert p (insert q (del G X))) : p ∈ S := by
    by_contra missing
    apply one q S _ ob
    intro t ht
    exact (Finset.mem_insert.1 (i ht)).resolve_left (fun eq => missing (eq ▸ ht))
  have he := needed sub
  have hf := needed (p := f) (q := e) (by rwa [Finset.insert_comm])
  have ne : e ≠ f := by
    rintro rfl
    exact one e S (by simpa using sub) ob
  rcases ChainEnds.obstruction_models ob with two | ⟨l, shape, g, inj, rfl⟩
  · have old := Finset.subset_insert_iff.1 (Finset.subset_insert_iff.1 sub)
    exact False.elim (((girth.del X).mono old).not_short (two.short_after_two e f))
  · exact paths.model_beta girth sep shape inj sub he hf ne

/-- Theorem S gives a map with both requested arcs, or the precise local
six-vertex configuration in the original exterior graph. -/
theorem Detours.map_or_beta {n : ℕ} (paths : Detours G X e f h) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (noReverse : (e.2,e.1) ≠ f) :
    Maps (insert e (insert f (del G X))) ∨ BetaSquare (del G X) e f := by
  by_cases mapped : Maps (insert e (insert f (del G X)))
  · exact Or.inl mapped
  · obtain ⟨o, d⟩ := paths.legal failure.graph.oriented failure.subcubic girth noReverse
    obtain ⟨S, sub, ob⟩ := failure.obstruction_smaller theoremS o d paths.smaller mapped
    exact Or.inr (paths.obstruction_beta ends girth sep sub ob)

/-- At least one of the two alternative reductions in §10.3(a) has a map. -/
theorem Detours.one_of_two_maps {n : ℕ} {g : ℕ × ℕ} {k : Fin 4 → ℕ}
    (first : Detours G X e f h) (second : Detours G X e g k) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (rf : (e.2,e.1) ≠ f) (rg : (e.2,e.1) ≠ g)
    (touch : ¬ Apart f g) (ne : f ≠ g) :
    Maps (insert e (insert f (del G X))) ∨ Maps (insert e (insert g (del G X))) := by
  rcases first.map_or_beta failure theoremS ends girth sep rf with map | B
  · exact Or.inl map
  rcases second.map_or_beta failure theoremS ends girth sep rg with map | C
  · exact Or.inr map
  · exact False.elim (first.incompatible second failure.graph.oriented failure.subcubic girth touch ne B C)

end RunTable
end Seven
