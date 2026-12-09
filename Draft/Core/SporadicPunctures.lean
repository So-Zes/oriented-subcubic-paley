module

public import Draft.Parts.Arcs.ObsTransport
public import Draft.Core.PaletteBridge

@[expose] public section

/-!
# Every single arc deletion in a sporadic obstruction maps

A certificate packs the eight vertex colours into three bits each. All
listed directed templates and their reversals are checked. Injectivity
is needed only on the named vertices occurring in the template.
-/

namespace Seven.SporadicPunctures

open Finset

abbrev Edge := Fin 8 × Fin 8

private def graph (i : Fin 4) (flip : Bool) : List Edge :=
  let edges := sporadic[i.val]'(by simp [sporadic])
  if flip then edges.map Prod.swap else edges

private def codes : Bool → Fin 4 → List ℕ
  | false => ![
      [14364740, 14241032, 85192, 14347400, 59016, 190088, 188552, 42632, 91784],
      [14314051, 189441, 14201985, 14277377, 13569, 79105, 14236929, 17665, 46337],
      [13285393, 1420609, 1420545, 5688705, 6999425, 4902273, 1742721, 14037377, 9245057, 1756545, 13290881, 1420673],
      [12633680, 9904641, 3065153, 12691073, 349505, 12690049, 2798913, 12691585, 5978305, 2991425, 6400129, 4302977]]
  | true => ![
      [144393, 14370049, 14370113, 103809, 116097, 50561, 49537, 124289, 214401],
      [140813, 14265416, 140808, 177928, 173832, 206600, 14374152, 169736, 141064],
      [350272, 354632, 354376, 419976, 7825544, 14271624, 12959880, 668296, 2720392, 681096, 9922696, 354440],
      [4475441, 977992, 1428680, 977800, 1522888, 8466632, 978120, 8469704, 1424584, 1432776, 2178248, 6372552]]

private def label (w : ℕ) (i : Fin 8) : Fin 7 := Fin.ofNat 7 ((w >>> (3 * i.val)) &&& 7)

private def checks (edges : List Edge) (ws : List ℕ) : Bool :=
  edges.all fun e => ws.any fun w => edges.all fun t =>
    t == e || Slice.arcT.testBit (7 * (label w t.1).val + (label w t.2).val)

private theorem tables : ∀ (b : Bool) (i : Fin 4), checks (graph i b) (codes b i) = true := by
  decide +kernel

private theorem puncture {l : List Edge} {packed : List ℕ} {e : Edge}
    (done : checks l packed = true) (he : e ∈ l.toFinset) : Maps (l.toFinset.erase e) := by
  obtain ⟨w,_,valid⟩ := List.any_eq_true.1 (List.all_eq_true.1 done e (List.mem_toFinset.1 he))
  refine ⟨label w, ?_⟩
  intro t ht
  obtain ⟨different,inside⟩ := mem_erase.1 ht
  have value := List.all_eq_true.1 valid t (List.mem_toFinset.1 inside)
  have bit : Slice.Arc (label w t.1).val (label w t.2).val := by
    simpa [Slice.Arc, different] using value
  exact (palette_arc_iff _ _).1 bit

private theorem actual {l : List Edge} {g : Fin 8 → ℕ} (hg : Set.InjOn g ↑(supp l.toFinset))
    (all : ∀ e ∈ l.toFinset, Maps (l.toFinset.erase e)) {arc : ℕ × ℕ}
    (member : arc ∈ arcsOf g l) : Maps ((arcsOf g l).erase arc) := by
  rw [arcsOf_eq_ren] at member ⊢
  obtain ⟨e,he,rfl⟩ := mem_ren.1 member
  have maps := (all e he).ren (g := g) (hg.mono (by exact_mod_cast supp_mono (erase_subset e l.toFinset)))
  apply maps.mono
  intro f hf
  obtain ⟨ne,old⟩ := mem_erase.1 hf
  obtain ⟨d,hd,rfl⟩ := mem_ren.1 old
  exact mem_ren.2 ⟨d,mem_erase.2 ⟨fun eq => ne (congrArg (fun t : Edge => (g t.1,g t.2)) eq),hd⟩,rfl⟩

private theorem listed {l : List Edge} (hl : l ∈ sporadic) (b : Bool) :
    ∃ i, graph i b = if b then l.map Prod.swap else l := by
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.1 hl
  exact ⟨⟨n,by simpa [sporadic] using hn⟩,rfl⟩

/-- Every single-edge-erased listed template maps after injective renaming. -/
theorem maps_erased {l : List Edge} (hl : l ∈ sporadic) (g : Fin 8 → ℕ)
    (hg : Set.InjOn g ↑(supp l.toFinset)) (b : Bool) {e : ℕ × ℕ}
    (he : e ∈ arcsOf g (if b then l.map Prod.swap else l)) :
    Maps ((arcsOf g (if b then l.map Prod.swap else l)).erase e) := by
  have inj : Set.InjOn g ↑(supp (if b then l.map Prod.swap else l).toFinset) := by
    cases b
    · exact hg
    · have eq : (l.map Prod.swap).toFinset = rev l.toFinset := by ext u; simp [rev]
      simpa [eq] using hg
  apply actual inj _ he
  obtain ⟨i,hi⟩ := listed hl b
  rw [← hi]
  intro edge h
  exact puncture (tables b i) h

end Seven.SporadicPunctures
