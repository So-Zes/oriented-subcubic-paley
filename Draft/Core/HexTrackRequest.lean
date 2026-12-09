module

public import Draft.Core.HexTrackShore

@[expose] public section

/-!
# Realizing the exterior requests of all hexagon cases

The interval cases use the two tree neighbours just before and after the
interval. They are distinct from both untouched run sites. The leaf case
uses only the request from the outside contact of q to the other source.
-/

namespace Seven.OppositeMarks

open AlternatingPath CleanWindow

variable {G : Arcs} {K X : Finset ℕ} {v p : Fin 6 → ℕ} {site port : ℕ → ℕ} {d n : ℕ} {m : Mode} {k : Kind}

structure FreeEnds (K : Finset ℕ) (left right z h : ℕ) : Prop where
  leftIn : left ∈ K
  rightIn : right ∈ K
  unequal : left ≠ right
  leftZ : left ≠ z
  leftH : left ≠ h
  rightZ : right ≠ z
  rightH : right ≠ h

private theorem packet {a x b y : ℕ} (oa : OuterAt G X a) (ox : OuterAt G X x)
    (ob : OuterAt G X b) (oy : OuterAt G X y) (ha : a ∉ K) (hb : b ∉ K) (hx : x ∈ K) (hy : y ∈ K)
    (apart : a ≠ b) (diff : x ≠ y) : FourOuter G X a x b y ∧ FourOuter G X x a b y := by
  have ax : a ≠ x := fun eq => ha (eq.symm ▸ hx)
  have ay : a ≠ y := fun eq => ha (eq.symm ▸ hy)
  have xb : x ≠ b := fun eq => hb (eq ▸ hx)
  have by' : b ≠ y := fun eq => hb (eq.symm ▸ hy)
  exact ⟨⟨by simp [ax,apart,ay,xb,diff,by'],oa,ox,ob,oy⟩,
    ⟨by simp [ax.symm,apart,ay,xb,diff,by'],ox,oa,ob,oy⟩⟩

theorem HexTrack.impossible (T : HexTrack m k G K v p d site port) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (inner : ObstructionTipSquare)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (ctx : TreeContext G K) (clean : NoGoodRun G K)
    (ok : Admissible m k) (free : m ≠ .leaf → FreeEnds K (port 0) (port d) (hexBoundary m p .z) (hexBoundary m p .h)) : False := by
  let X := hexRemoved m v site d
  obtain ⟨support,size,axes,left,right⟩ := T.shore ctx failure.subcubic girth clean
  have one {u w : ℕ} (hu : OuterAt G X u) (hw : OuterAt G X w) (ne : u ≠ w) (far : ¬ Nb G u w) :
      ∃ f, QMap (del G X) f ∧ paley (f u) (f w) :=
    failure.one_arc theoremS ends girth (Finset.card_pos.1 (by omega)) support hu hw ne (fun e => far (Nb.of_mem' e))
  have dead {f : ℕ → Colour} (map : QMap (del G X) f) (asked : HexDemand m (f (port 0)) (f (port d))
      (f (p 0)) (f (p 3)) (f (hexBoundary m p .z)) (f (hexBoundary m p .h))) : False :=
    failure.bad (T.maps ctx failure.subcubic girth clean ok map asked)
  have H := T.ring
  obtain ⟨_,qOut,rOut⟩ := H.outside ctx failure.subcubic clean
  have apart := H.outer_apart girth sep
  cases m with
  | pent => cases T.hex
  | v2 q r =>
    have endData := free (by intro eq; cases eq)
    let t := if q then port d else port 0
    have eqt : (∀ f : ℕ → Colour, f t = if q then f (port d) else f (port 0)) := fun f => by cases q <;> rfl
    have hT : OuterAt G X t ∧ t ∈ K ∧ t ≠ p 2 ∧ t ≠ p 4 := by
      cases q
      · exact ⟨left,endData.leftIn,endData.leftZ,endData.leftH⟩
      · exact ⟨right,endData.rightIn,endData.rightZ,endData.rightH⟩
    cases r with
    | false =>
      have ports := (packet (axes .r) (axes .h) (axes .q) hT.1 rOut qOut H.second.leftIn hT.2.1 apart.symm hT.2.2.2.symm).2
      have far := (H.consecutive girth (3 : Fin 6)).2
      obtain ⟨f,map,arc,ne⟩ := ports.arc_inequality failure theoremS inner ends girth support size (fun nb => far nb.symm)
      have diff : f (p 0) ≠ f t := ne
      rw [eqt f] at diff
      exact dead map ⟨diff,arc⟩
    | true =>
      have ports := (packet (axes .r) (axes .z) (axes .q) hT.1 rOut qOut H.first.rightIn hT.2.1 apart.symm hT.2.2.1.symm).1
      have far := (H.consecutive girth (2 : Fin 6)).2
      obtain ⟨f,map,arc,ne⟩ := ports.arc_inequality failure theoremS inner ends girth support size (fun nb => far nb.symm)
      have diff : f (p 0) ≠ f t := ne
      rw [eqt f] at diff
      exact dead map ⟨diff,arc⟩
  | v1InIn =>
    have pins := free (by decide)
    have ports := (packet (axes .q) left (axes .r) right qOut rOut pins.leftIn pins.rightIn apart pins.unequal).1
    obtain ⟨f,map,a,b⟩ := ports.inequalities failure theoremS inner ends girth support size
    exact dead map ⟨a,b⟩
  | v1InOut =>
    have adj := H.consecutive girth (5 : Fin 6)
    obtain ⟨f,map,h⟩ := one (axes .h) (axes .q) adj.1 adj.2
    exact dead map h
  | v1OutIn =>
    have adj := H.consecutive girth (2 : Fin 6)
    obtain ⟨f,map,h⟩ := one (axes .z) (axes .r) adj.1 adj.2
    exact dead map h
  | leaf =>
    have adj := H.consecutive girth (5 : Fin 6)
    obtain ⟨f,map,h⟩ := one (axes .q) (axes .h) adj.1.symm (fun e => adj.2 e.symm)
    exact dead map h

end Seven.OppositeMarks
