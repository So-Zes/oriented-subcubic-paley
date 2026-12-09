module

public import Draft.Core.Pentagon

@[expose] public section

/-!
# Adding one vertex to a graph of girth five

The new neighbours must be independent, and any two different new
neighbours have no common old neighbour. This criterion will be used
twice for the pure source and pure sink of the through-pentagon surgery.
-/

namespace Seven
variable {V : Type*} {G J : Finset (V × V)}

theorem Girth5.add_center (g : Girth5 G) (z : V)
    (old : ∀ x y, x ≠ z → y ≠ z → Nb J x y → Nb G x y)
    (independent : ∀ a b, Nb J z a → Nb J z b → ¬ Nb J a b)
    (apart : ∀ a b m, a ≠ b → m ≠ z → Nb J z a → Nb J z b → Nb J a m → ¬ Nb J b m) :
    Girth5 J := by
  constructor
  · intro a b c ab bc ac
    by_cases az : a = z
    · exact independent b c (az ▸ ab) (az ▸ ac) bc
    by_cases bz : b = z
    · exact independent a c (bz ▸ ab.symm) (bz ▸ bc) ac
    by_cases cz : c = z
    · exact independent a b (cz ▸ ac.symm) (cz ▸ bc.symm) ab
    exact g.three _ _ _ (old _ _ az bz ab) (old _ _ bz cz bc) (old _ _ az cz ac)
  · intro a b c d ac bd ab bc cd da
    by_cases az : a = z
    · exact apart b d c bd (az ▸ ac.symm) (az ▸ ab) (az ▸ da.symm) bc cd.symm
    by_cases bz : b = z
    · exact apart a c d ac (bz ▸ bd.symm) (bz ▸ ab.symm) (bz ▸ bc) da.symm cd
    by_cases cz : c = z
    · exact apart b d a bd (cz ▸ ac) (cz ▸ bc.symm) (cz ▸ cd) ab.symm da
    by_cases dz : d = z
    · exact apart a c b ac (dz ▸ bd) (dz ▸ da) (dz ▸ cd.symm) ab bc.symm
    exact g.four a b c d ac bd (old _ _ az bz ab) (old _ _ bz cz bc) (old _ _ cz dz cd) (old _ _ dz az da)

end Seven
