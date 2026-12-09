module

public import Draft.Core.BoundedBits

@[expose] public section

/-!
# Recovering graph colourings from the short arc certificates

List incidence counts give the graph degrees because the arc list has no
repeated edge. When a row is restricted to four vertices, all listed arcs
use the four ports, and each port occurs because its degree is two.
-/

namespace Seven.Bounded

private theorem read4 {p : Fin 4 → Bool} (checked : (List.finRange 4).all p=true)
    (i : Fin 4) : p i=true := List.all_eq_true.1 checked i (List.mem_finRange _)

private theorem site_mem {r : Entry} {v : V} (found : r.includesSite v=true) :
    v ∈ Finset.univ.image r.site := by
  obtain ⟨i,_,atSite⟩ := List.any_eq_true.1 found
  exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,of_decide_eq_true atSite⟩

theorem Entry.HasChecks.sound {r : Entry} (checked : r.HasChecks) : r.valid := by
  obtain ⟨l,mask,nd,distinct,degree,small,tests⟩ := checked
  have drawn : graph r.mask = l.toFinset := by
    ext e
    simp [mask,bits_iff]
  have names (a b : Fin 4) : r.site a=r.site b → a=b :=
    of_decide_eq_true (read4 (read4 distinct a) b)
  have count (i : Fin 4) : deg l.toFinset (r.site i)=2 := by
    simp only [deg,nd.card_eq_countP]
    exact of_decide_eq_true (read4 degree i)
  refine ⟨names,fun i => by rw [drawn]; exact count i,?_,?_⟩
  · intro restricted
    have sites : supp l.toFinset = Finset.univ.image r.site := by
      ext v
      constructor
      · intro inside
        obtain ⟨w,nb⟩ := mem_supp.1 inside
        rcases nb with edge | edge
        · exact site_mem (Bool.and_eq_true_iff.1
            (List.all_eq_true.1 (small restricted) (v,w) (List.mem_toFinset.1 edge))).1
        · exact site_mem (Bool.and_eq_true_iff.1
            (List.all_eq_true.1 (small restricted) (w,v) (List.mem_toFinset.1 edge))).2
      · intro present
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 present
        exact deg_pos.1 (by rw [count]; decide +kernel)
    rw [drawn,sites,Finset.card_image_of_injective _ (fun a b h => names a b h)]
    decide +kernel
  · intro k
    have values := read4 tests k
    cases entry : r.menu.data.1[k.val]? with
    | none => simp [Entry.test,entry]
    | some j =>
      simp only [Entry.localTest,entry,Bool.and_eq_true] at values
      simp only [Entry.test,entry,decide_eq_true_eq]
      refine ⟨fun e he => ?_,fun i => of_decide_eq_true (read4 values.2 i)⟩
      have present := (bits_iff l e).1 (by rwa [← mask])
      exact of_decide_eq_true (List.all_eq_true.1 values.1 e present)

end Seven.Bounded
