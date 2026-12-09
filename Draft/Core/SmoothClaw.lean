module

public import Draft.Core.SmoothFamily
public import Draft.Core.MarkPalette
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# The smooth three-arm claw

After removing the centre and its neighbours, mark each of the three
directed two-paths at the neighbours. Any map of the marked exterior
extends over the claw because three marks exclude at most six labels.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {v : ℕ}

def ball1 (G : Finset (ℕ × ℕ)) (v : ℕ) := insert v (nbs G v)

structure SmoothClaw (G : Finset (ℕ × ℕ)) (v : ℕ) where
  family : SmoothFamily G (ball1 G v)
  arms_eq : family.arms = nbs G v
  legs : ∀ a ∈ nbs G v, Star G a v (family.left a) (family.right a)

theorem exists_smooth_claw (g : C4C G) (girth : Girth5 G)
    (smooth : ∀ a, Nb G v a → ¬ Blocks G a v) : Nonempty (SmoothClaw G v) := by
  classical
  have data : ∀ a : ℕ, ∃ l r, a ∈ nbs G v → Star G a v l r ∧ (l,a) ∈ G ∧ (a,r) ∈ G := by
    intro a
    by_cases ha : a ∈ nbs G v
    · have va := mem_nbs.1 ha
      obtain ⟨b,c,star⟩ := exists_star₁ g.oriented (g.cubic _ va.right_mem) va.symm
      obtain ⟨s,sb,sc⟩ := (star.not_blocks_iff g.oriented).1 (smooth a va)
      cases s
      · exact ⟨b,c,fun _ => ⟨star,sb,sc⟩⟩
      · exact ⟨c,b,fun _ => ⟨star.swap,sc,sb⟩⟩
    · exact ⟨0,0,fun h => (ha h).elim⟩
  choose l r H using data
  have outside {a b : ℕ} (ha : a ∈ nbs G v) (ab : Nb G a b) (vb : v ≠ b) : b ∉ ball1 G v := by
    intro m
    rcases Finset.mem_insert.1 m with eq | nb
    · exact vb eq.symm
    · exact girth.three _ _ _ (mem_nbs.1 ha) ab (mem_nbs.1 nb)
  let family : SmoothFamily G (ball1 G v) := {
    arms := nbs G v, left := l, right := r, removed := Finset.subset_insert ..
    left_out := fun a ha => outside ha (H a ha).1.nb₂ (H a ha).1.ab
    right_out := fun a ha => outside ha (H a ha).1.nb₃ (H a ha).1.ac
    incoming := fun a ha => (H a ha).2.1
    outgoing := fun a ha => (H a ha).2.2 }
  exact ⟨family,rfl,fun a ha => (H a ha).1⟩

theorem SmoothClaw.restore (h : SmoothClaw G v) (o : Oriented G) (d : deg G v = 3)
    (map : Maps h.family.graph) : Maps G := by
  obtain ⟨f,hf⟩ := map
  let p := h.family
  let U := nbs G v
  have arms : p.arms = U := h.arms_eq
  have size : U.card = 3 := (deg_eq_card_nbs o v).symm.trans d
  have fromArm (a : ℕ) (ha : a ∈ U) : a ∈ p.arms := arms ▸ ha
  let s (a : ℕ) := dir G a v
  have marked (a : ℕ) (ha : a ∈ U) : paley (f (p.right a)) (f (p.left a)) :=
    hf (p.edge a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fromArm a ha)))
  obtain ⟨c, admissible⟩ := choose_mark_labels U size.le (f ∘ p.left) (f ∘ p.right) s marked
  have chooseArm (a : ℕ) : ∃ x, a ∈ U →
      paley (f (p.left a)) x ∧ paley x (f (p.right a)) ∧ incident (s a) x c := by
    by_cases ha : a ∈ U
    · obtain ⟨x,hx⟩ := admissible a ha
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose label spec using chooseArm
  let paint (i : ℕ) := if i = v then c else if i ∈ U then label i else f i
  have pivot : paint v = c := by simp [paint]
  have arm (a : ℕ) (ha : a ∈ U) : paint a = label a := by
    have ne := (o.ne_of_nb (mem_nbs.1 ha)).symm
    simp [paint,ne,ha]
  have tail (i : ℕ) (hi : i ∉ ball1 G v) : paint i = f i := by
    simp only [ball1,Finset.mem_insert,not_or] at hi
    simp only [paint, U, ite_eq_right hi.1, ite_eq_right hi.2]
  have at_arm (a : ℕ) (ha : a ∈ U) (w : ℕ) (b : Bool) (ar : SArc G b a w) :
      incident b (paint a) (paint w) := by
    rw [arm a ha]
    obtain ⟨l,r,t⟩ := spec a ha
    rcases ((h.legs a ha).nb w).1 ar.nb with rfl | rfl | rfl
    · rw [pivot,ar.eq_dir o]
      exact t
    · have eq := ar.unique o (sarc_false.2 (p.incoming a (fromArm a ha)))
      rw [eq,tail _ (p.left_out _ (fromArm a ha))]
      exact incident_false.2 l
    · have eq := ar.unique o (sarc_true.2 (p.outgoing a (fromArm a ha)))
      rw [eq,tail _ (p.right_out _ (fromArm a ha))]
      exact incident_true.2 r
  refine ⟨paint,qmap_iff_sarc.2 (fun u w b edge => ?_)⟩
  by_cases hu : u ∈ U
  · exact at_arm u hu w b edge
  by_cases hw : w ∈ U
  · exact incident_not.1 (at_arm w hw u (!b) edge.symm)
  have u_out : u ∉ ball1 G v := fun k => (Finset.mem_insert.1 k).elim
    (fun eq => hw (mem_nbs.2 (eq ▸ edge.nb))) hu
  have w_out : w ∉ ball1 G v := fun k => (Finset.mem_insert.1 k).elim
    (fun eq => hu (mem_nbs.2 (eq ▸ edge.nb.symm))) hw
  rw [tail u u_out,tail w w_out]
  have old : QMap (del G (ball1 G v)) f := hf.mono Finset.subset_union_left
  exact old.sarc (sarc_del.2 ⟨edge,u_out,w_out⟩)

end Seven
