module

public import Draft.Core.ThroughFrameCheck

@[expose] public section

/-!
# Edge masks for pentagon deletion witnesses

A catalogue witness is checked once on its required edges. A physical
placement can then use it whenever the placement contains all those bits.
-/

namespace Seven.Through.Frame
open TwoSites PairTable

private theorem fits_of_bits {small large : ℕ} (incl : small &&& large = small)
    (w : Witness) (yes : w.fits small = true) : w.fits large = true := by
  have bit (i : ℕ) (hit : small.testBit i = true) : large.testBit i = true := by
    have eq := congrArg (fun k : ℕ => k.testBit i) incl
    simpa only [Nat.testBit_and,hit,Bool.true_and] using eq
  have nb (a b : Vertex) (h : near small a b = true) : near large a b = true := by
    simp only [near,Bool.or_eq_true] at h ⊢
    exact h.imp (bit _) (bit _)
  have track (x a b c y : Vertex) (h : path small x a b c y = true) :
      path large x a b c y = true := by
    simp only [path,Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨d,xa⟩,ab⟩,bc⟩,cy⟩ := h
    exact ⟨⟨⟨⟨d,nb _ _ xa⟩,nb _ _ ab⟩,nb _ _ bc⟩,nb _ _ cy⟩
  cases w with
  | tri a b c =>
    simp only [Witness.fits,Bool.and_eq_true] at yes ⊢
    exact ⟨⟨nb _ _ yes.1.1,nb _ _ yes.1.2⟩,nb _ _ yes.2⟩
  | quad a b c d =>
    simp only [Witness.fits,Bool.and_eq_true] at yes ⊢
    obtain ⟨⟨⟨⟨ok,ab⟩,bc⟩,cd⟩,da⟩ := yes
    exact ⟨⟨⟨⟨ok,nb _ _ ab⟩,nb _ _ bc⟩,nb _ _ cd⟩,nb _ _ da⟩
  | fork x y a b c d e f =>
    simp only [Witness.fits,Bool.and_eq_true] at yes ⊢
    obtain ⟨⟨⟨dif,xy⟩,p⟩,q⟩ := yes
    exact ⟨⟨⟨dif,nb _ _ xy⟩,track _ _ _ _ _ p⟩,track _ _ _ _ _ q⟩

/-- An obstruction certified on a subset of the physical edge bits survives in the whole frame. -/
theorem conflict_of_required_mask {small : ℕ} {l : List Arc} (w : Witness)
    (cert : w.fits small = true) (subset : small &&& pack l = small) :
    ¬ Girth5 l.toFinset ∨ ¬ NoSharedPentagon l.toFinset :=
  w.conflict (fits_of_bits subset w cert)

def maskFits (keys : ℕ → ℕ) (size word i m : ℕ) : Bool :=
  let j := (word >>> (16*i)) % 65536
  decide (j < size) && (keys j &&& m == keys j)

def masksCheck (keys : ℕ → ℕ) (size word : ℕ) (l ms : List Edge) : Bool :=
  if (ends ms).Nodup then
    let old := pack (base l ms)
    let fixed := old ||| pack (inner.map (Prod.map patchVertex patchVertex))
    maskFits keys size word 0 old ||
      ((choices (ends ms).length).zipIdx).all fun (ns,i) =>
        maskFits keys size word i (fixed ||| pack (contacts (ends ms) ns))
  else true

private theorem conflict_of_mask {keys : ℕ → ℕ} {size word i : ℕ}
    (sound : ∀ j < size, ∃ w : Witness, w.fits (keys j) = true)
    {l : List Arc} (test : maskFits keys size word i (pack l) = true) :
    ¬ Girth5 l.toFinset ∨ ¬ NoSharedPentagon l.toFinset := by
  simp only [maskFits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  obtain ⟨w,ok⟩ := sound _ test.1
  exact w.conflict (fits_of_bits test.2 w ok)

theorem masks_sound {keys : ℕ → ℕ} {size word : ℕ} {l ms : List Edge} {ns : List Port}
    (sound : ∀ j < size, ∃ w : Witness, w.fits (keys j) = true)
    (distinct : (ends ms).Nodup) (nd : ns.Nodup) (len : ns.length = (ends ms).length)
    (pass : masksCheck keys size word l ms = true) :
    ¬ Girth5 (frame l ms ns).toFinset ∨ ¬ NoSharedPentagon (frame l ms ns).toFinset := by
  simp only [masksCheck,ite_eq_left distinct,Bool.or_eq_true] at pass
  rcases pass with intact | allNames
  · rcases conflict_of_mask sound intact with short | shared
    · exact Or.inl fun g => short (g.mono (base_subset l ms ns))
    · exact Or.inr fun s => shared (s.mono (base_subset l ms ns))
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.1 (len ▸ mem_choices nd)
    have member : (ns,j) ∈ (choices (ends ms).length).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact (List.getElem?_eq_getElem hj).trans (congrArg some eq)
    apply conflict_of_mask (word := word) (i := j) sound
    rw [frame_pack]
    exact List.all_eq_true.1 allNames (ns,j) member

end Seven.Through.Frame
