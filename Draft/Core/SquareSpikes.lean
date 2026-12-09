module

public import Draft.Core.SquareWords
public import Draft.Core.SquareChart

@[expose] public section

/-!
# A common boundary colouring for square words

A word of at least two squares accepts a single 1 and three zeroes in
every port order. Every one of the 256 primary orientations extends one
of these four boundary colourings. Each row packs the position of the 1
into two bits and the four corner colours into three bits apiece.
-/

namespace Seven
open SquareMasks SquareChain

namespace SquareSpike

def spike (i j : Fin 4) : Fin 7 := if j = i then 1 else 0

private def rows : List ℕ := [
  0x214c, 0x14a5, 0x252a, 0x2188, 0x1a87, 0x2288, 0x2228, 0x2c47, 0x142c, 0xa88, 0xa28, 0xd8a, 0xc28, 0x2265, 0xc4c, 0x118c,
  0xa98, 0x1420, 0x1475, 0xa20, 0x1175, 0xc20, 0xc50, 0x2220, 0x2158, 0x1430, 0x1450, 0xaad, 0x1150, 0x11ad, 0x1198, 0x2238,
  0x21a8, 0x2168, 0x21cc, 0x21c8, 0x22cc, 0x2268, 0x22a8, 0x22ac, 0xacc, 0xa68, 0xaa8, 0xaac, 0xca8, 0xcc8, 0x11cc, 0xc68,
  0x2160, 0xad0, 0x1460, 0xab0, 0x1160, 0xcb0, 0xc60, 0xc78, 0x21b8, 0x14b0, 0x1470, 0x1478, 0x1170, 0x11b0, 0x22b8, 0x11d0,
  0x2628, 0x1665, 0x2528, 0x2588, 0x23a9, 0x2388, 0x2328, 0x1565, 0x162c, 0xb88, 0xb28, 0xd88, 0xe28, 0x23a5, 0x152c, 0xe88,
  0xd50, 0x1620, 0xb50, 0xb20, 0x202e, 0xe20, 0xe50, 0x2320, 0x2558, 0x1630, 0x1350, 0x1330, 0x1550, 0x88e, 0x2358, 0x1530,
  0x25cc, 0x2668, 0x26a8, 0x2568, 0x23a8, 0x23ac, 0x23cc, 0x23c8, 0xba8, 0xdc8, 0xbcc, 0xd68, 0x15cc, 0xe68, 0xea8, 0xeac,
  0x1660, 0xbb0, 0xd60, 0xbd0, 0xe60, 0xe78, 0x1560, 0xeb0, 0x1670, 0x13b0, 0x16b8, 0x16b0, 0x23b8, 0x15d0, 0x1570, 0x1578,
  0x1c28, 0x2a8c, 0x2a2c, 0x3188, 0x3428, 0x1a88, 0x1a28, 0x1988, 0x314c, 0x2a88, 0x2a28, 0x318c, 0x2c28, 0x328c, 0x322c, 0x2988,
  0x3150, 0x1c38, 0x1c58, 0x2a30, 0x2950, 0x2c30, 0x2c50, 0x3230, 0x2a98, 0x1c20, 0x1c50, 0x2a20, 0x1950, 0x2c20, 0x2c58, 0x1a20,
  0x31a8, 0x3168, 0x2a05, 0x1c68, 0x19a8, 0x1968, 0x1aa8, 0x3468, 0x2c7, 0x2a68, 0x2aa8, 0x467, 0x29a8, 0x2968, 0x3205, 0x2c68,
  0x3170, 0x31b0, 0x3195, 0x2ab0, 0x2970, 0x29b0, 0x2c70, 0x32b0, 0x3160, 0x1cb0, 0x1c60, 0x310d, 0x1960, 0x19b0, 0x2c60, 0x1ab0,
  0x2e2c, 0x3388, 0x3328, 0x1d88, 0x1e28, 0x2b8c, 0x3528, 0x3588, 0x2e28, 0x338c, 0x332c, 0x2e88, 0x354c, 0x2b88, 0x2b28, 0x358c,
  0x1d58, 0x2e30, 0x3350, 0x3330, 0x3550, 0x1e38, 0x2b50, 0x2b30, 0x1d50, 0x2e20, 0x2e58, 0x3320, 0x2b98, 0x1e20, 0x1e50, 0x2b20,
  0x33a8, 0x1dc8, 0x1d85, 0x1d68, 0x2b05, 0x1e68, 0x1ea8, 0x3568, 0x3305, 0x2e68, 0x2ea8, 0x2e89, 0x2ba8, 0x2b89, 0x3585, 0x2bc8,
  0x2e70, 0x33b0, 0x1d99, 0x2eb0, 0x2cce, 0x2bb0, 0x3570, 0x2bd0, 0x2e60, 0x1dd0, 0x1d60, 0x30ae, 0x1e60, 0x350d, 0x3560, 0x1eb0]

private def packed (o : Fin 256) : ℕ := rows[o.val]?.getD 0

private def singled (o : Fin 256) : Fin 4 := Fin.ofNat 4 (packed o)

private def colours (o : Fin 256) (i : Fin 4) : Fin 7 :=
  Fin.ofNat 7 (((packed o) >>> (2+3*i.val)) % 8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem row_ok : ∀ (o : Fin 256) (i : Fin 4),
    incident (o.val.testBit i.val) (colours o i) (colours o (i+1)) ∧
    incident (o.val.testBit (4+i.val)) (colours o i) (spike (singled o) i) := by decide +kernel

theorem fits (o : Fin 256) : ∃ j a, Fits o.val a (spike j) :=
  ⟨singled o,colours o,fun i => (row_ok o i).1,fun i => (row_ok o i).2⟩

private theorem chain_row : ∀ (n : Fin 7), 2 ≤ n.val → ∀ j : Fin 4,
    has (state n) (spike j 0) (spike j 1) (spike j 2) (spike j 3) = true := by decide +kernel

theorem chain_colours {k : Fin 7} {A : Finset (ℕ × ℕ)} {s : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4))
    (word : Word k A (s (π 0)) (s (π 1)) (s (π 2)) (s (π 3))) (long : 2 ≤ k.val) (j : Fin 4) :
    ∃ f, QMap A f ∧ f ∘ s = spike j := by
  have eq (i : Fin 4) : spike j (π i) = spike (π.symm j) i := by
    simp only [spike,← π.eq_symm_apply]
  have hit : has (state k) (spike j (π 0)) (spike j (π 1)) (spike j (π 2)) (spike j (π 3)) = true := by
    simp only [eq]
    exact chain_row k long _
  obtain ⟨f,map,a,b,c,d⟩ := word.colour hit
  refine ⟨f,map,funext fun i => ?_⟩
  obtain ⟨i,rfl⟩ := π.surjective i
  change f (s (π i)) = _
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

end SquareSpike

theorem C4C.support_four_pole {G : Finset (ℕ × ℕ)} {X : Finset ℕ} (h : C4C G) (sub : X ⊆ supp G)
    (large : 2 ≤ X.card) (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4) :
    supp (del G X) = supp G \ X := by
  apply Finset.Subset.antisymm supp_del
  intro v hv
  obtain ⟨old,outside⟩ := Finset.mem_sdiff.1 hv
  have bound := h.fourPole_degree sub large room four hv
  have balance := deg_del h.oriented outside
  have full := h.cubic v old
  exact deg_pos.1 (by omega)

theorem SquareChart.word_maps {G : Finset (ℕ × ℕ)} {n : ℕ} {c s : Fin 4 ↪ ℕ} {o : Fin 256}
    (m : SquareChart G c s o) (h : CoreFailure n G) (π : Equiv.Perm (Fin 4)) {k : Fin 7}
    (word : Word k (del G (squareVertices c)) (s (π 0)) (s (π 1)) (s (π 2)) (s (π 3))) : Maps G := by
  have size : (squareVertices c).card = 4 := by simp [squareVertices]
  have num := h.order
  have ten := h.ten
  have four := h.graph.square_cut (by omega) c m.edge
  have full := h.graph.support_four_pole m.subset (by omega) (by omega) four
  have card := Finset.card_sdiff_add_card_eq_card m.subset
  have long : 2 ≤ k.val := by
    by_contra! small
    have cube := word.small_state small
    rw [full] at cube
    omega
  obtain ⟨j,a,fit⟩ := SquareSpike.fits o
  obtain ⟨f,map,vals⟩ := SquareSpike.chain_colours π word long j
  exact m.maps_fit h.graph.oriented map (vals ▸ fit)

end Seven
