module

public import Draft.Core.PaletteMaskData
import all Init.Data.Array.Basic

@[expose] public section

/-!
# Bounded palettes meet the 24 enlarged-square masks

The masks occupy successive 343-bit lanes. Shifting their common page by
the four palette indices reads one position of every mask at once.
-/

namespace Seven.Bounded.GrowthSupport

private def page : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000001003ffffffffff81ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff88ffffffffffc07fdfefd46ffcf77f69b7fe75fe745ff440d51fbf3fff7e7aeeaf8d37bd90377eb01b6767d7001000109600ffeedfacdffbfefff36ffcebfcf8ffe881aa3e7e7ffef4f5dd5f1a6d7b006efd6236cecfbe002000a12801fff7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7ffdfbf7efdfbf7efdfbc7de9bdfa05fef45bf402dd1d1f1a6d7e306fef703446ce8f76b01fa76747f7cfbf52cff7fffffffffffff8ffd3ebf5abfde8b7e805aa3a3e34daf404dfdaf0688d9d1eed66364ede8fee9f7fa19beffffffffffffff5f7a6f7f857f9d16fd0035474fc69b5f841bbbd80d11b3a3ddac07e9d9d1fdf37fd1b3fdfffffffffffffc7bf500d13f3248ed1f1bed7d7f7eefcffffeb81a2367c7ffc5bff3ef5dffeedfacdff9ffc004000425803af7ea03a23e61919a3f37dafafaedff9ffffd703446cf8fff8f7fe7debbffddbf59bff3ff800800084b0071efd407ec7cc823b47c6bb5fdd1fb7f3ffffae0688d9f1ffd3effcfbdf7feff7ea3ffe7ff1010004016007f7f7f7f7f7f3fbfbfbfbfbf9fdfdfdfdfdfcfefefefefefeff7f7f7f7f7f3fbfbfbfbfbf9fdfdfdfdfffcfefefefefffe7f7fff7f7f7f3fbfbfbfbfbf9fdfdfdfdfdfcfefefefefefe7f7f7f7fff7f2080000001001fdfdfdfdfffcfefefefefefe7f7f7f7f7f7f3fbfbfbfbfbfbfdfdfdfdfdfcfefefefffefe4100002000003fbdb6bb3fbf1bdf97dbdf9f4fab6dae222ac7c7f7f7df17756be2fb6b3189bde405dcf9fd0840000015007efdfbf7efdfdfbf7efdfbf7f7ffdfbf7efdfdfbf7efdfbf7f7efdfbf7efdfdfbf7efdfbfff7efdfbf7efcfebefe7ef65e5f3f7b7d1f7b3aa3a2afbd069fddd1d7ffd7d366ea6da3ebc475f7a7d1a67400401100840165b5e405dcf81ec47cf8aefa7b636e7f7f7f3d01b31776bbb75bdfdf5ddfcf6dafcdefcfe842000000a8023a3afbd368d1f8d468ed5db5fefe7ef6c6de3b7e351ae3637fba8fbdbfaf97dfcfdecbded0010044021003a3f434d5f5a1aa3a28fbd96a68dd1d347d68de3ef47af646c71b7a3d5a633ea3b2afbd0ebfdfdfdfdfffc03fffffffffffe03fffffffffffe83fffffffffffe03fffffffffffe03fffffffffffe07fffffffffffe0027ffdfbf7efdfc07efdfbf7efdf807efdfbf7efdf807efffbf7efdf817efdfbf7efdfa07efdfbf7efdf8000fffbf7efdfbf80fdfbf7efdfbf20fdfbf7efdfbf00fdfbf7efdfbf02fdfbf7efdfff40fdfbf7efdfbf00

private def markers : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000001

private def tested (code : Nat) :=
  (((paletteWord code).shifts page) &&& markers) == markers

private theorem lanes : ∀ g : Fin 24, GrowthBits.lane 343 page g.val=cover g := by decide +kernel

private theorem marked : ∀ g : Fin 24, markers.testBit (343*g.val)=true := by decide +kernel

private theorem good0 : (growthCodes[0].all tested)=true := by decide +kernel
private theorem good1 : (growthCodes[1].all tested)=true := by decide +kernel
private theorem good2 : (growthCodes[2].all tested)=true := by decide +kernel
private theorem good3 : (growthCodes[3].all tested)=true := by decide +kernel
private theorem good4 : (growthCodes[4].all tested)=true := by decide +kernel
private theorem good5 : (growthCodes[5].all tested)=true := by decide +kernel
private theorem good6 : (growthCodes[6].all tested)=true := by decide +kernel
private theorem good7 : (growthCodes[7].all tested)=true := by decide +kernel
private theorem good8 : (growthCodes[8].all tested)=true := by decide +kernel
private theorem good9 : (growthCodes[9].all tested)=true := by decide +kernel
private theorem good10 : (growthCodes[10].all tested)=true := by decide +kernel
private theorem good11 : (growthCodes[11].all tested)=true := by decide +kernel
private theorem good12 : (growthCodes[12].all tested)=true := by decide +kernel
private theorem good13 : (growthCodes[13].all tested)=true := by decide +kernel
private theorem good14 : (growthCodes[14].all tested)=true := by decide +kernel
private theorem good15 : (growthCodes[15].all tested)=true := by decide +kernel
private theorem good16 : (growthCodes[16].all tested)=true := by decide +kernel
private theorem good17 : (growthCodes[17].all tested)=true := by decide +kernel
private theorem good18 : (growthCodes[18].all tested)=true := by decide +kernel
private theorem good19 : (growthCodes[19].all tested)=true := by decide +kernel
private theorem good20 : (growthCodes[20].all tested)=true := by decide +kernel

private theorem faithful : ∀ (n : Nat) (bound : n<21),
    ((growthCodes[n]'bound).all tested)=true
  | 0, _ => good0
  | 1, _ => good1
  | 2, _ => good2
  | 3, _ => good3
  | 4, _ => good4
  | 5, _ => good5
  | 6, _ => good6
  | 7, _ => good7
  | 8, _ => good8
  | 9, _ => good9
  | 10, _ => good10
  | 11, _ => good11
  | 12, _ => good12
  | 13, _ => good13
  | 14, _ => good14
  | 15, _ => good15
  | 16, _ => good16
  | 17, _ => good17
  | 18, _ => good18
  | 19, _ => good19
  | 20, _ => good20
  | _+21, bound => by omega

theorem meet (g : Fin 24) (m : Menu) (k : Fin 24) : m.growthMask k &&& cover g ≠ 0 := by
  have test := Vector.all_eq_true.1 (faithful m.val m.isLt) k.val k.isLt
  have eq : ((m.growthWord k).shifts page &&& markers)=markers := beq_iff_eq.mp test
  have bit := congrArg (fun n : Nat => n.testBit (343*g.val)) eq
  have hit : ((m.growthWord k).shifts page).testBit (343*g.val)=true := by
    simpa only [Nat.testBit_and,marked,Bool.and_true] using bit
  change (m.growthWord k).mask &&& cover g ≠ 0
  rw [← lanes g]
  exact (m.growthWord k).nonzero _ (((m.growthWord k).read page g.val).trans hit)

end Seven.Bounded.GrowthSupport
