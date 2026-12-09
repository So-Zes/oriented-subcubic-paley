module

public import Draft.Parts.Arcs.Calc

@[expose] public section

/-!
# Pentagons meeting along an edge

Specify the common edge by its two endpoints. Each incident pentagon then
has a unique way to list its other four edges in order. This expresses
§7.2 without a choice of a starting vertex on a graph cycle.
-/

namespace Seven

variable {V : Type*} {G : Finset (V × V)}

def PentPath (A : Finset (V × V)) (x a b c y : V) : Prop :=
  [x,a,b,c,y].Nodup ∧ Nb A x a ∧ Nb A a b ∧ Nb A b c ∧ Nb A c y

def NoSharedPentagon (A : Finset (V × V)) : Prop :=
  ∀ x y a b c d e f, Nb A x y → PentPath A x a b c y → PentPath A x d e f y →
    a = d ∧ b = e ∧ c = f

theorem PentPath.mono {A B : Finset (V × V)} (sub : A ⊆ B) {x a b c y : V}
    (p : PentPath A x a b c y) : PentPath B x a b c y :=
  ⟨p.1, p.2.1.mono sub, p.2.2.1.mono sub, p.2.2.2.1.mono sub, p.2.2.2.2.mono sub⟩

theorem NoSharedPentagon.mono {A B : Finset (V × V)} (h : NoSharedPentagon B)
    (sub : A ⊆ B) : NoSharedPentagon A :=
  fun _ _ _ _ _ _ _ _ uv p q => h _ _ _ _ _ _ _ _ (uv.mono sub) (p.mono sub) (q.mono sub)

theorem Girth5.nb_ne (g : Girth5 G) {v w : V} (e : Nb G v w) : v ≠ w := by
  rintro rfl
  exact g.three _ _ _ e e e

theorem PentPath.reverse {x a b c y : V} (p : PentPath G x a b c y) :
    PentPath G y c b a x := by
  obtain ⟨distinct, xa, ab, bc, cy⟩ := p
  refine ⟨?_, cy.symm, bc.symm, ab.symm, xa.symm⟩
  simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using
    List.nodup_reverse.2 distinct

/-- Reroot the description at the next edge, traversing the long path back
around the pentagon from the same first vertex. -/
theorem PentPath.next {x a b c y : V} (p : PentPath G x a b c y) (xy : Nb G x y) :
    PentPath G x y c b a := by
  obtain ⟨distinct, _, ab, bc, cy⟩ := p
  refine ⟨?_, xy, cy.symm, bc.symm, ab.symm⟩
  simp only [List.nodup_cons, List.mem_cons, not_or] at distinct ⊢
  grind

/-- Two different exterior contacts of consecutive pentagon vertices are
distinct, and no edge joins them. -/
theorem Girth5.consecutive_ports {x y p q : V} (g : Girth5 G) (xy : Nb G x y)
    (xp : Nb G x p) (yq : Nb G y q) (xq : x ≠ q) (yp : y ≠ p) : p ≠ q ∧ ¬ Nb G p q := by
  refine ⟨fun e => g.three _ _ _ xy yq (e ▸ xp), fun e => ?_⟩
  exact g.four x y q p xq yp xy yq e.symm xp.symm

/-- The two exterior contacts at an edge cannot have a common neighbour.
It would give a second pentagon at exactly that edge. -/
theorem NoSharedPentagon.no_common_port {x a b c y p q w : V} (h : NoSharedPentagon G)
    (g : Girth5 G) (base : PentPath G x a b c y) (xy : Nb G x y)
    (xp : Nb G x p) (yq : Nb G y q) (pa : p ≠ a) (xq : x ≠ q) (yp : y ≠ p)
    (pw : Nb G p w) (qw : Nb G q w) : False := by
  have pq := (g.consecutive_ports xy xp yq xq yp).1
  have xw : x ≠ w := by
    rintro rfl
    exact g.three _ _ _ yq qw xy.symm
  have yw : y ≠ w := by
    rintro rfl
    exact g.three _ _ _ xp pw xy
  have pth : PentPath G x p w q y := by
    refine ⟨?_, xp, pw, qw.symm, yq.symm⟩
    have := g.nb_ne xp
    have := g.nb_ne xy
    have := g.nb_ne yq
    have := g.nb_ne pw
    have := g.nb_ne qw
    simp only [List.nodup_cons, List.mem_cons, not_or]
    grind
  exact pa (h _ _ _ _ _ _ _ _ xy pth base).1

/-- Exterior ports at distance two around the pentagon have different names
and cannot be adjacent. For the latter assertion use the other pentagon at
the edge from the first vertex to the intermediate cycle vertex. -/
theorem NoSharedPentagon.distance_two_ports {x a b c y p q : V} (h : NoSharedPentagon G)
    (g : Girth5 G) (base : PentPath G x a b c y) (xy : Nb G x y)
    (xp : Nb G x p) (bq : Nb G b q)
    (hp : p ∉ [x,a,b,c,y]) (hq : q ∉ [x,a,b,c,y]) : p ≠ q ∧ ¬ Nb G p q := by
  have old := base.next xy
  obtain ⟨distinct, xa, ab, _, _⟩ := base
  have xb : x ≠ b := by
    intro e
    exact (List.nodup_cons.1 distinct).1 (by simp [e])
  simp only [List.mem_cons, not_or] at hp hq
  refine ⟨fun e => g.four _ _ _ _ xb (Ne.symm hp.2.1) xa ab (e ▸ bq) xp.symm, fun pq => ?_⟩
  have alt : PentPath G x p q b a := by
    refine ⟨?_, xp, pq, bq.symm, ab.symm⟩
    have := g.nb_ne pq
    simp only [List.nodup_cons, List.mem_cons, not_or] at distinct ⊢
    grind
  exact hp.2.2.2.2.1 (h _ _ _ _ _ _ _ _ xa alt old).1

end Seven
