module

public import Draft.Core.BoundedGraphList
public import Draft.Core.ExteriorKeys
public import Draft.Core.PairTable

@[expose] public section

/-!
# Decoding the admissible cuts of a bounded cubic template

A remaining mask either has a certified palette or contains one of the
34 dense subdrawings. The centre-pair masks are computed once, and only
edges of the cubic template are visited by the finite test.
-/

namespace Seven.Bounded

private instance (e f : E) : Decidable (PairTable.Apart e f) := by unfold PairTable.Apart; infer_instance

def members (m : ℕ) := edges.filter fun e => m.testBit (position e)

theorem mem_members {m : ℕ} {e : E} : e ∈ members m ↔ e ∈ graph m := by
  rcases e with ⟨u,v⟩
  simp [members,edges,edge_mem]

def adjB (m : ℕ) (a b : V) := m.testBit (position (a,b)) || m.testBit (position (b,a))

theorem adjB_iff {m : ℕ} {a b : V} : adjB m a b=true ↔ Nb (graph m) a b := by
  simp [adjB,Bool.or_eq_true,Nb]

def clean (m : ℕ) (e : E) := !((List.finRange 10).any fun i => adjB m e.1 i && adjB m e.2 i)

theorem clean_of {m : ℕ} {e : E} (avoid : ∀ v, Nb (graph m) e.1 v → ¬Nb (graph m) e.2 v) : clean m e=true := by
  simp only [clean,Bool.not_eq_true',List.any_eq_false]
  intro v _ both
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.1 both
  exact avoid v (adjB_iff.1 left) (adjB_iff.1 right)

def passes (m : ℕ) := recorded m || excluded.any (fun d => (m &&& d) == d)

theorem pass_read {m : ℕ} (h : passes m=true) :
    recorded m=true ∨ ∃ d ∈ excluded, graph d ⊆ graph m := by
  simp only [passes,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at h
  exact h.imp_right fun ⟨d,mem,eq⟩ => ⟨d,mem,graph_mono (by rwa [Nat.and_comm])⟩

private def keep : Array ℕ := #[
  0xffbfeffbfeffbfeffbfeff800,0xff3fcff3fcff3fcff3fc00000,0xfebfafebfafebfafe800fe800,0xfdbf6fdbf6fdbf6003f6fd800,
  0xfbbeefbbeefb800fbbeefb800,0xf7bdef7bde003def7bdef7800,0xefbbeef800efbbeefbbeef800,0xdfb7e0037edfb7edfb7edf800,
  0xbf800bfafebfafebfafebf800,0x1fe7f9fe7f9fe7f9fe7f800,0xff3fcff3fcff3fcff3fc00000,0xff7fdff7fdff7fdff7fd003fd,
  0xfe7f9fe7f9fe7f9fe400003f9,0xfd7f5fd7f5fd7f5003f5003f5,0xfb7edfb7edfb400fb7ed003ed,0xf77ddf77dd003ddf77dd003dd,
  0xef7bdef400ef7bdef7bd003bd,0xdf77d0037ddf77ddf77d0037d,0xbf400bf6fdbf6fdbf6fd002fd,0x1fd7f5fd7f5fd7f5fd001fd,
  0xfebfafebfafebfafe800fe800,0xfe7f9fe7f9fe7f9fe400003f9,0xfeffbfeffbfeffbfec00feffb,0xfcff3fcff3fcff300000fcff3,
  0xfafebfafebfac00fac00fafeb,0xf6fdbf6fdb003dbf6c00f6fdb,0xeefbbeec00eefbbeec00eefbb,0xdef7b0037bdef7bdec00def7b,
  0xbec00beefbbeefbbec00beefb,0x1fb7edfb7edfb7ec007edfb,0xfdbf6fdbf6fdbf6003f6fd800,0xfd7f5fd7f5fd7f5003f5003f5,
  0xfcff3fcff3fcff300000fcff3,0xfdff7fdff7fdff7003f7fdff7,0xf9fe7f9fe7f9c00003e7f9fe7,0xf5fd7f5fd7003d7003d7f5fd7,
  0xedfb7edc00edfb7003b7edfb7,0xddf7700377ddf7700377ddf77,0xbdc00bdef7bdef7002f7bdef7,0x1f77ddf77ddf7001f77ddf7,
  0xfbbeefbbeefb800fbbeefb800,0xfb7edfb7edfb400fb7ed003ed,0xfafebfafebfac00fac00fafeb,0xf9fe7f9fe7f9c00003e7f9fe7,
  0xfbfeffbfeffbc00fbfeffbfef,0xf3fcff3fcf00000f3fcff3fcf,0xebfafebc00ebc00ebfafebfaf,0xdbf6f0036fdbc00dbf6fdbf6f,
  0xbbc00bbeefbbc00bbeefbbeef,0x1ef7bdef7bc007bdef7bdef,0xf7bdef7bde003def7bdef7800,0xf77ddf77dd003ddf77dd003dd,
  0xf6fdbf6fdb003dbf6c00f6fdb,0xf5fd7f5fd7003d7003d7f5fd7,0xf3fcff3fcf00000f3fcff3fcf,0xf7fdff7fdf003dff7fdff7fdf,
  0xe7f9fe7c000039fe7f9fe7f9f,0xd7f5f0035f0035fd7f5fd7f5f,0xb7c00b7edf002dfb7edfb7edf,0x1df77ddf001df77ddf77ddf,
  0xefbbeef800efbbeefbbeef800,0xef7bdef400ef7bdef7bd003bd,0xeefbbeec00eefbbeec00eefbb,0xedfb7edc00edfb7003b7edfb7,
  0xebfafebc00ebc00ebfafebfaf,0xe7f9fe7c000039fe7f9fe7f9f,0xeffbfefc00effbfeffbfeffbf,0xcff3f00000cff3fcff3fcff3f,
  0xafc00afc00afebfafebfafebf,0x1bf6fc006fdbf6fdbf6fdbf,0xdfb7e0037edfb7edfb7edf800,0xdf77d0037ddf77ddf77d0037d,
  0xdef7b0037bdef7bdec00def7b,0xddf7700377ddf7700377ddf77,0xdbf6f0036fdbc00dbf6fdbf6f,0xd7f5f0035f0035fd7f5fd7f5f,
  0xcff3f00000cff3fcff3fcff3f,0xdff7f0037fdff7fdff7fdff7f,0x9fc000027f9fe7f9fe7f9fe7f,0x17f0017f5fd7f5fd7f5fd7f,
  0xbf800bfafebfafebfafebf800,0xbf400bf6fdbf6fdbf6fd002fd,0xbec00beefbbeefbbec00beefb,0xbdc00bdef7bdef7002f7bdef7,
  0xbbc00bbeefbbc00bbeefbbeef,0xb7c00b7edf002dfb7edfb7edf,0xafc00afc00afebfafebfafebf,0x9fc000027f9fe7f9fe7f9fe7f,
  0xbfc00bfeffbfeffbfeffbfeff,0x3fcff3fcff3fcff3fcff,0x1fe7f9fe7f9fe7f9fe7f800,0x1fd7f5fd7f5fd7f5fd001fd,
  0x1fb7edfb7edfb7ec007edfb,0x1f77ddf77ddf7001f77ddf7,0x1ef7bdef7bc007bdef7bdef,0x1df77ddf001df77ddf77ddf,
  0x1bf6fc006fdbf6fdbf6fdbf,0x17f0017f5fd7f5fd7f5fd7f,0x3fcff3fcff3fcff3fcff,0x1ff7fdff7fdff7fdff7fdff]


def retained (z w : V) := keep[position (z,w)]?.getD 0

private def eligible (z w : V) (e : E) : Bool :=
  decide ((e.1≠z ∧ e.1≠w) ∧ (e.2≠z ∧ e.2≠w))

private theorem retained_sparse : ∀ z w, retained z w = bits (edges.filter (eligible z w)) := by
  decide +kernel

private theorem retained_eq (z w : V) : retained z w = code (del Finset.univ {z,w}) := by
  rw [retained_sparse,code]
  apply congrArg bits
  apply List.filter_congr
  intro e _
  simp [eligible,mem_del,not_or]

def plain (m : ℕ) : Bool :=
  let es := members m
  (es.all fun e => !(clean m e) || passes (m &&& retained e.1 e.2)) &&
    (decide ((supp (graph m)).card < 6) || es.all fun e => es.all fun f =>
      !(decide (PairTable.Apart e f)) || passes (omitArc (omitArc m e) f))

theorem from_tree {m : ℕ} {e : E} (checked : plain m=true) (edge : e ∈ graph m)
    (none : ∀ v, Nb (graph m) e.1 v → ¬Nb (graph m) e.2 v) : passes (cutPair m e.1 e.2)=true := by
  have test := List.all_eq_true.1 (Bool.and_eq_true_iff.1 checked).1 e (mem_members.2 edge)
  simpa only [clean_of none,Bool.not_true,Bool.false_or,retained_eq,cutPair] using test

theorem from_arcs {m : ℕ} {e f : E} (checked : plain m=true) (left : e ∈ graph m) (right : f ∈ graph m)
    (apart : PairTable.Apart e f) (six : 6 ≤ (supp (graph m)).card) : passes (omitArc (omitArc m e) f)=true := by
  have rest := (Bool.and_eq_true_iff.1 checked).2
  have enough : ¬ (supp (graph m)).card < 6 := by omega
  simp only [decide_eq_false enough,Bool.false_or] at rest
  have test := List.all_eq_true.1 (List.all_eq_true.1 rest e (mem_members.2 left)) f (mem_members.2 right)
  simpa only [decide_eq_true apart,Bool.not_true,Bool.false_or] using test

end Seven.Bounded
