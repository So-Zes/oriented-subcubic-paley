module

public import Draft.Core.PathStateClosure
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Reading alternating endpoint relations as actual maps of a named path

Each new site is fresh for the coloured vertices and the previous contact
arcs. Exterior ports may coincide. The resulting map agrees with the
prescribed exterior labelling outside all path sites.
-/

namespace Seven.AlternatingPath

open CleanWindow

abbrev Arcs := Finset (ℕ × ℕ)

def signedEdge (out : Bool) (x y : ℕ) : ℕ × ℕ := if out then (x,y) else (y,x)

theorem signed_edge_iff {out : Bool} {u v : ℕ} {g : ℕ → Colour} :
    paley (g (signedEdge out u v).1) (g (signedEdge out u v).2) ↔ incident out (g u) (g v) := by
  cases out <;> simp [signedEdge]

/-- Start at a port of colour zero and append one fresh named site at a time. -/
inductive Frame (k : Kind) (start firstPort : ℕ) : ℕ → Bool → ℕ → ℕ → Finset ℕ → Arcs → Prop where
  | first (apart : firstPort ≠ start) :
      Frame k start firstPort 0 k.pathOut start firstPort {start} {signedEdge k.portOut start firstPort}
  | snoc {d out last previous X A} (old : Frame k start firstPort d out last previous X A)
      (site port : ℕ) (fresh : site ∉ X) (unused : site ∉ supp A) (exterior : port ∉ insert site X) :
      Frame k start firstPort (d+1) (!out) site port (insert site X)
        (insert (signedEdge out last site) (insert (signedEdge (!out) site port) A))

theorem Frame.ends_in {k start firstPort d out last previous X A}
    (frame : Frame k start firstPort d out last previous X A) : start ∈ X ∧ last ∈ X := by
  induction frame with
  | first => simp
  | snoc _ _ _ _ _ _ ih => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_self ..⟩

def Draws (f : ℕ → Colour) (start last : ℕ) (X : Finset ℕ) (A : Arcs)
    (R : Colour → Colour → Prop) : Prop :=
  ∀ x y, R x y → ∃ g, QMap A g ∧ g start = x ∧ g last = y ∧ ∀ i ∉ X, g i = f i

private inductive Prefix (k : Kind) : ℕ → Bool → Colour → (Colour → Colour → Prop) → Prop where
  | first : Prefix k 0 k.pathOut 0 (Start k)
  | snoc {d out t R} (old : Prefix k d out t R) (port : Colour) :
      Prefix k (d+1) (!out) port (Snoc out port R)

private theorem Prefix.mature {k d out t R} (p : Prefix k d out t R) (large : 2 ≤ d) :
    Realised k out t R := by
  induction p with
  | first => omega
  | @snoc e s last rel prev port ih =>
    cases e with
    | zero => omega
    | succ e =>
      cases e with
      | zero =>
        cases prev with
        | snoc head a =>
          cases head
          simpa only [Bool.not_not] using (Realised.base (k:=k) last port)
      | succ e => exact .snoc (ih (by omega)) port

private theorem Frame.prefix_drawing {k start firstPort d out last previous X A}
    (frame : Frame k start firstPort d out last previous X A) {f : ℕ → Colour} (zero : f firstPort = 0) :
    ∃ R, Prefix k d out (f previous) R ∧ Draws f start last X A R := by
  induction frame with
  | first apart =>
    refine ⟨Start k,zero ▸ Prefix.first,fun x y initial => ?_⟩
    let g := Function.update f start x
    have x0 : g start = x := Function.update_self ..
    have p0 : g firstPort = 0 := (Function.update_of_ne apart ..).trans zero
    refine ⟨g,?_,x0,x0.trans initial.1,?_⟩
    · intro e he
      obtain rfl := Finset.mem_singleton.1 he
      exact signed_edge_iff.2 (by simpa only [x0,p0] using initial.2)
    · intro i hi
      exact Function.update_of_ne (by simpa using hi) ..
  | @snoc d sign last prev X A old site port fresh unused exterior ih =>
    obtain ⟨R,record,draw⟩ := ih
    refine ⟨Snoc sign (f port) R,.snoc record _,fun x y ⟨z,old_xy,zy,yp⟩ => ?_⟩
    obtain ⟨g,hg,hstart,hlast,fixed⟩ := draw x z old_xy
    let h := Function.update g site y
    have hsite : h site = y := Function.update_self ..
    have away {i : ℕ} (hi : i ∈ X) : h i = g i :=
      Function.update_of_ne (fun (eq : i = site) => fresh (eq ▸ hi)) ..
    have hlast' : h last = z := (away old.ends_in.2).trans hlast
    have hport : h port = f port := (Function.update_of_ne
      (fun (eq : port = site) => exterior (Finset.mem_insert.2 (Or.inl eq))) y g).trans
      (fixed _ (fun hp => exterior (Finset.mem_insert_of_mem hp)))
    refine ⟨h,?_,(away old.ends_in.1).trans hstart,hsite,?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with at1 | he
      · subst e
        exact signed_edge_iff.2 (by simpa only [hlast',hsite] using zy)
      rcases Finset.mem_insert.1 he with at2 | old_edge
      · subst e
        exact signed_edge_iff.2 (by simpa only [hsite,hport] using yp)
      · have left : e.1 ≠ site := fun eq => unused (eq ▸ fst_mem_supp old_edge)
        have right : e.2 ≠ site := fun eq => unused (eq ▸ snd_mem_supp old_edge)
        simpa only [h,Function.update_of_ne left,Function.update_of_ne right] using hg e old_edge
    · intro i hi
      have gone : i ≠ site ∧ i ∉ X := by simpa only [Finset.mem_insert, not_or] using hi
      exact (Function.update_of_ne gone.1 ..).trans (fixed i gone.2)

/-- The representative table applies to the actual graph-facing feasibility relation. -/
theorem Frame.drawing {k start firstPort d out last previous X A}
    (frame : Frame k start firstPort d out last previous X A) {f : ℕ → Colour}
    (zero : f firstPort = 0) (large : 2 ≤ d) :
    ∃ R, Realised k out (f previous) R ∧ Draws f start last X A R := by
  obtain ⟨R,record,draw⟩ := frame.prefix_drawing zero
  exact ⟨R,record.mature large,draw⟩

end Seven.AlternatingPath
