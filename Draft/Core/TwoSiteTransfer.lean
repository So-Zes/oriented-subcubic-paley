module

public import Draft.Core.TwoSiteCheck

@[expose] public section

/-!
# Transporting a four-mark subdivision with two attachment sites

The names of unused model vertices are unrestricted. The two real sites
are fresh for both the old vertices and the four subdividing vertices.
Each subdividing vertex can have either site as its neighbour.
-/

namespace Seven.TwoSites
open PairTable RunTable MarkTable

private abbrev Name := Slot ⊕ Bool

private def tag (i : Vertex) : Name :=
  if h : i.val < 8 then .inl (.inl ⟨i.val,h⟩)
  else if h' : i.val < 12 then .inl (.inr ⟨i.val-8,by omega⟩)
  else .inr (decide (i.val ≠ 12))

private theorem old_tag : ∀ i : Slot, tag (liftSlot i) = .inl i := by decide +kernel
private theorem mid_tag : ∀ i : Fin 4, tag (mid i) = .inl (.inr i) := by decide +kernel
private theorem site_tag : ∀ b : Bool, tag (side b) = .inr b := by decide +kernel
private theorem tag_inj : ∀ i j : Vertex, i.val < 14 → j.val < 14 → tag i = tag j → i = j := by decide +kernel

private def code (f : Fin 4 → Bool) : ℕ :=
  (f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat

private theorem code_ok : ∀ f : Fin 4 → Bool, code f < 16 ∧ ∀ j : Fin 4, (code f).testBit j.val = f j := by
  decide +kernel

/-- Transport the frame indicated by the actual four contact directions. -/
theorem frame_exists {l ms : List Edge} {G : Finset (ℕ × ℕ)}
    (g : Fin 8 → ℕ) (z : Fin 4 → ℕ) (sites : Bool → ℕ) (sub : ms.Sublist l) (len : ms.length = 4)
    (ig : Set.InjOn g ↑(supp l.toFinset)) (iz : Function.Injective z) (isites : Function.Injective sites)
    (disj : ∀ i ∈ supp l.toFinset, ∀ j, g i ≠ z j)
    (disjSites : ∀ i ∈ supp l.toFinset, ∀ j, g i ≠ sites j)
    (midSites : ∀ i j, z i ≠ sites j)
    (oldEdges : ∀ e ∈ old l ms, Nb G (g e.1) (g e.2))
    (newEdges : ∀ (j : Fin 4) (e : Edge), ms[j.val]? = some e → Nb G (g e.1) (z j) ∧ Nb G (z j) (g e.2))
    (between : Nb G (sites false) (sites true)) (contacts : ∀ i, ∃ b, Nb G (z i) (sites b)) :
    ∃ j < 16, (Girth5 G → Girth5 (frame l ms j).toFinset) ∧
      (NoSharedPentagon G → NoSharedPentagon (frame l ms j).toFinset) := by
  choose f joined using contacts
  let j := code f
  let prime : Slot → Prop := Sum.elim (fun i => i ∈ supp l.toFinset) (fun i => i.val < ms.length)
  let active : Name → Prop := Sum.elim prime (fun _ => True)
  let inner : Slot → ℕ := Sum.elim g z
  let atName : Name → ℕ := Sum.elim inner sites
  let paint (i : Vertex) := atName (tag i)
  have comp (i : Slot) : paint (liftSlot i) = inner i := by simp [paint,old_tag,atName]
  have extra (b : Bool) : paint (side b) = sites b := by simp [paint,site_tag,atName]
  have mark (i : Fin 4) : paint (mid i) = z i := by simp [paint,mid_tag,atName,inner]
  have smallMid : ∀ i : Fin 4, (mid i).val < 14 := by decide +kernel
  have smallSide : ∀ b : Bool, (side b).val < 14 := by decide +kernel
  have smallSlot : ∀ i : Slot, (liftSlot i).val < 14 := by decide +kernel
  have arc {e : Arc} (he : e ∈ frame l ms j) :
      (e.1.val < 14 ∧ active (tag e.1)) ∧ (e.2.val < 14 ∧ active (tag e.2)) ∧
        Nb G (paint e.1) (paint e.2) := by
    rcases List.mem_append.1 he with pair | arms
    · rcases List.mem_append.1 pair with es | seam
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.1 es
        obtain ⟨a,b,ed⟩ := expand_arcs g z sub oldEdges newEdges hp
        refine ⟨⟨smallSlot _,?_⟩,⟨smallSlot _,?_⟩,?_⟩
        · change active (tag (liftSlot p.1))
          rw [old_tag]
          exact a
        · change active (tag (liftSlot p.2))
          rw [old_tag]
          exact b
        · simpa only [Prod.map_fst,Prod.map_snd,comp] using ed
      · obtain rfl := List.mem_singleton.1 seam
        exact ⟨⟨by decide,True.intro⟩,⟨by decide,True.intro⟩,
          by change Nb G (paint (side false)) (paint (side true)); rwa [extra,extra]⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.1 arms
      change (_ ∧ active (tag (mid i))) ∧ (_ ∧ active (tag (side _))) ∧ Nb G (paint (mid i)) (paint (side _))
      rw [site_tag,mid_tag,mark,extra,(code_ok f).2 i]
      exact ⟨⟨smallMid _,by change i.val < ms.length; omega⟩,⟨smallSide _,True.intro⟩,joined i⟩
  have nb {a b : Vertex} (h : Nb (frame l ms j).toFinset a b) :
      (a.val < 14 ∧ active (tag a)) ∧ (b.val < 14 ∧ active (tag b)) ∧ Nb G (paint a) (paint b) := by
    rcases h with h | h
    · exact arc (List.mem_toFinset.1 h)
    · obtain ⟨b',a',hi⟩ := arc (List.mem_toFinset.1 h)
      exact ⟨a',b',hi.symm⟩
  have liftInj : ∀ a b, active a → active b → atName a = atName b → a = b := by
    rintro ((a | a) | a) ((b | b) | b) ha hb eq
    · exact congrArg (Sum.inl ∘ Sum.inl) (ig ha hb eq)
    · exact False.elim (disj a ha b eq)
    · exact False.elim (disjSites a ha b eq)
    · exact False.elim (disj b hb a eq.symm)
    · exact congrArg (Sum.inl ∘ Sum.inr) (iz eq)
    · exact False.elim (midSites a b eq)
    · exact False.elim (disjSites b hb a eq.symm)
    · exact False.elim (midSites b a eq.symm)
    · exact congrArg Sum.inr (isites eq)
  have inj : Set.InjOn paint ↑(supp (frame l ms j).toFinset) := by
    intro a ha b hb eq
    obtain ⟨_,na⟩ := mem_supp.1 ha
    obtain ⟨_,nb'⟩ := mem_supp.1 hb
    have first := (nb na).1
    have second := (nb nb').1
    exact tag_inj a b first.1 second.1 (liftInj _ _ first.2 second.2 eq)
  exact ⟨j,(code_ok f).1,fun h => girth_of_neighbours h paint inj (fun {_ _} h => (nb h).2.2),
    fun h => h.pull paint inj (fun {_ _} h => (nb h).2.2)⟩

end Seven.TwoSites
