module

public import Draft.Parts.Kernel.RowSplit

@[expose] public section

/-!
# Gate tables of the single clusters, part 93

For each stencil `P i` the words `W i` (colourings of the core, three bits per vertex) cover every normalized
boundary assignment except the indices `B i` (`T i`); `S i` gives a directed request for every sign pattern of the
ports that allows an exceptional index (`plan i`).  Large tables are checked in slices of their leading digits
(`N i_t…`, see `Parts.Kernel.RowSplit`).
-/
namespace Seven.GateG1
open Seven.GateMirror
local notation "ℕ" => Nat
set_option Elab.async false
/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1860 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1860 : List ℕ := [101413, 55635, 210113, 190850, 78566, 119620, 157069, 165398, 215131, 10913, 41117, 18186, 82227, 7252, 4180, 13577, 55955, 9505, 168630, 153009, 79654, 18506, 90844, 4756, 199179, 158797, 107821, 35155, 223322, 120065, 48362, 21140, 66278, 93084, 140681, 136046, 144246, 2723, 166294, 109613, 24650]

def B1860 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1860 : coverage (radices P1860.kinds) P1860.rules W1860 ||| exceptions B1860 = Slice.ones (radices P1860.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1861 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1861 : List ℕ := [165398, 157069, 119620, 78566, 190850, 210113, 55635, 199179, 3157, 137070, 84915, 26714, 101413, 21172, 13609, 44253, 70364, 140721, 158797, 51562, 55955, 176774, 223298, 74993, 111873, 11365, 149930, 37724, 2699, 116008, 137046, 107829, 84875, 198739, 153457, 144809, 219651, 10913, 8353, 197837, 84403, 184500]

def B1861 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1861 : coverage (radices P1861.kinds) P1861.rules W1861 ||| exceptions B1861 = Slice.ones (radices P1861.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1862 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1862 : List ℕ := [210113, 55635, 199179, 190850, 119620, 157069, 78566, 165398, 137070, 44253, 84915, 18186, 109861, 2131, 55955, 18506, 41117, 111913, 223322, 4756, 185012, 16650, 7252, 109605, 9505, 2723, 135278, 158797, 112494, 70428, 140721, 170390, 14113, 1293, 101413, 72604, 10913, 40168, 124677, 4180, 27722, 202840, 132942, 215755]

def B1862 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1862 : coverage (radices P1862.kinds) P1862.rules W1862 ||| exceptions B1862 = Slice.ones (radices P1862.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1863 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1863 : List ℕ := [210113, 55635, 101413, 190850, 78566, 165398, 157069, 119620, 44253, 137070, 84915, 7252, 199179, 55955, 678, 82227, 116008, 143465, 4756, 185012, 223322, 1293, 219203, 124293, 5910, 224285, 139377, 172720, 79654, 59738, 217924, 144809, 206937, 49322, 201436, 42205, 86900, 149611, 15458, 41629, 20628, 222730, 150027, 70878, 139]

def B1863 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1863 : coverage (radices P1863.kinds) P1863.rules W1863 ||| exceptions B1863 = Slice.ones (radices P1863.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1864 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1864 : List ℕ := [165398, 119620, 157069, 190850, 210113, 199179, 78566, 55635, 101413, 42221, 21172, 26714, 13609, 140713, 219203, 13577, 18514, 136054, 4772, 111873, 59738, 168582, 215107, 140681, 134253, 86772, 79670, 107821, 88475, 77029, 103268, 169494, 70388, 51538, 60629, 144809, 67382, 47442, 101421]

def B1864 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1864 : coverage (radices P1864.kinds) P1864.rules W1864 ||| exceptions B1864 = Slice.ones (radices P1864.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1865 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1865 : List ℕ := [119620, 157069, 165398, 210113, 190850, 199179, 78566, 55635, 4772, 44269, 109861, 18514, 219203, 176774, 101413, 78630, 198747, 84891, 13577, 156749, 55443, 5910, 124165, 47442, 152969, 137078, 93084, 10913, 202840, 49322, 215755, 7252, 135278, 140681, 123716, 178178, 218113, 19083, 184964, 186755, 18578, 70372]

def B1865 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1865 : coverage (radices P1865.kinds) P1865.rules W1865 ||| exceptions B1865 = Slice.ones (radices P1865.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1866 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1866 : List ℕ := [119620, 157069, 165398, 210113, 190850, 199179, 78566, 55635, 101413, 84379, 18514, 9481, 168582, 215107, 111913, 135278, 172720, 107781, 223322, 169494, 41117, 18186, 23179, 26706, 177942, 145230, 55963, 140713, 116008, 215563, 109669, 38742, 86772, 123524, 35483, 36053, 185729, 141173, 221892, 132493, 154123, 58605, 123716]

def B1866 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1866 : coverage (radices P1866.kinds) P1866.rules W1866 ||| exceptions B1866 = Slice.ones (radices P1866.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1867 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1867 : List ℕ := [210113, 101413, 119620, 190850, 199179, 157069, 55635, 78566, 137046, 13609, 84875, 165398, 219203, 109861, 176774, 26714, 41117, 41653, 48362, 172720, 1814, 111873, 72940, 135278, 59738, 137310, 69916, 170384, 44261, 51058, 153457, 132173, 178306, 144809, 215755, 91341, 11429, 169878, 19019, 59546, 83243, 211010, 176646]

def B1867 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1867 : coverage (radices P1867.kinds) P1867.rules W1867 ||| exceptions B1867 = Slice.ones (radices P1867.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1868 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1868 : List ℕ := [119620, 157069, 165398, 190850, 78566, 101413, 210113, 55635, 199179, 84875, 13609, 137046, 11365, 176774, 219203, 124165, 21172, 135278, 116008, 49322, 202840, 86900, 41653, 48362, 50411, 41117, 86772, 185012, 1806, 134229, 207197, 180914, 678, 59738, 199717, 186771, 111873, 2131, 189058, 132622, 88131, 8369, 91404, 45766, 197835]

def B1868 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1868 : coverage (radices P1868.kinds) P1868.rules W1868 ||| exceptions B1868 = Slice.ones (radices P1868.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1869 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1869 : List ℕ := [210113, 55635, 101413, 157069, 78566, 199179, 190850, 119620, 136054, 18186, 135278, 84915, 7252, 165398, 26714, 13609, 44253, 16650, 21156, 55955, 21172, 79670, 124165, 137070, 70364, 49322, 164518, 219675, 18514, 47466, 215107, 140721, 68515, 170646, 19562, 107781, 219203, 137326]

def B1869 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1869 : coverage (radices P1869.kinds) P1869.rules W1869 ||| exceptions B1869 = Slice.ones (radices P1869.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1870 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1870 : List ℕ := [55635, 101413, 210113, 157069, 119620, 190850, 78566, 165398, 44253, 84915, 137070, 55955, 107781, 169622, 156749, 67382, 215107, 199179, 158797, 78630, 26706, 10913, 135278, 116008, 8353, 168630, 177718, 132173, 67366, 47466, 55443, 60629, 215131, 219675, 82227, 70372, 210121, 182674, 7268]

def B1870 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1870 : coverage (radices P1870.kinds) P1870.rules W1870 ||| exceptions B1870 = Slice.ones (radices P1870.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1871 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1871 : List ℕ := [210113, 55635, 101413, 157069, 165398, 78566, 119620, 190850, 44253, 84915, 137070, 55955, 199179, 79670, 158829, 7252, 35483, 135278, 215107, 9505, 60629, 168630, 145230, 4772, 219675, 182674, 219203, 107821, 4756, 88995, 206025, 67382, 107781, 125997, 182064, 18506, 18186, 82227, 49322, 137326, 48362, 108864]

def B1871 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1871 : coverage (radices P1871.kinds) P1871.rules W1871 ||| exceptions B1871 = Slice.ones (radices P1871.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1872 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1872 : List ℕ := [210113, 101413, 157069, 119620, 55635, 190850, 78566, 199179, 84915, 137046, 44253, 137070, 13609, 26714, 165398, 21172, 215627, 109861, 18186, 41117, 10913, 16650, 7252, 69916, 35989, 68387, 4204, 99597, 136046, 90844, 176774, 134229, 219203, 49842, 182706, 59546, 176806, 23188, 175000, 8481, 144489, 12449]

def B1872 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1872 : coverage (radices P1872.kinds) P1872.rules W1872 ||| exceptions B1872 = Slice.ones (radices P1872.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1873 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1873 : List ℕ := [210113, 55635, 101413, 157069, 119620, 78566, 190850, 199179, 84915, 44253, 165398, 137070, 55955, 134229, 67342, 4756, 26714, 13609, 172720, 82227, 84875, 7252, 41117, 44261, 18186, 153457, 35491, 124165, 139441, 174744, 215147, 173488, 136046, 210153, 48170, 181512, 93084, 98981, 206041, 142233, 8289, 104528, 12577, 171024, 12393]

def B1873 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1873 : coverage (radices P1873.kinds) P1873.rules W1873 ||| exceptions B1873 = Slice.ones (radices P1873.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1874 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1874 : List ℕ := [210113, 101413, 119620, 165398, 190850, 157069, 78566, 55635, 44269, 84875, 9481, 169622, 18514, 199179, 219203, 13609, 137078, 124165, 164534, 135278, 10913, 153457, 7252, 79670, 26714, 215107, 51546, 55963, 66342, 123748, 4772, 18186, 142233, 93084, 34963, 123396, 101669, 115976, 182658, 190490, 103952]

def B1874 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1874 : coverage (radices P1874.kinds) P1874.rules W1874 ||| exceptions B1874 = Slice.ones (radices P1874.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1875 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1875 : List ℕ := [210113, 101413, 55635, 157069, 119620, 165398, 78566, 190850, 199179, 84379, 137046, 44261, 135278, 13577, 10913, 55963, 182674, 35491, 168630, 158829, 9481, 67382, 88995, 7252, 59738, 219787, 79670, 215131, 144617, 26706, 60461, 126053, 136054, 210121, 21172, 206025, 168582, 57626, 99629, 10329, 8281]

def B1875 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1875 : coverage (radices P1875.kinds) P1875.rules W1875 ||| exceptions B1875 = Slice.ones (radices P1875.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1876 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1876 : List ℕ := [176966, 59482, 68259, 219523, 132365, 123588, 218497, 132878, 178498, 66214, 124101, 60509, 153009, 35925, 90844, 34899, 113709, 149326, 169814, 22033, 14881, 222413, 76187, 4756, 187059, 18506, 51562, 9505, 26125, 158733, 2131, 79398, 22930, 111462, 222409, 215947, 18507, 18250]

def B1876 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1876 : coverage (radices P1876.kinds) P1876.rules W1876 ||| exceptions B1876 = Slice.ones (radices P1876.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1877 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1877 : List ℕ := [123588, 132365, 219523, 34899, 176966, 68259, 59482, 109797, 144681, 214409, 86708, 169814, 178498, 140717, 215947, 77029, 124101, 35925, 38742, 132878, 22033, 218497, 185872, 70390, 223771, 158765, 9481, 113709, 38125, 184964, 23179, 51547, 112962, 182658, 168576]

def B1877 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1877 : coverage (radices P1877.kinds) P1877.rules W1877 ||| exceptions B1877 = Slice.ones (radices P1877.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1878 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1878 : List ℕ := [176966, 34899, 218497, 109797, 86708, 132365, 219523, 123588, 178498, 35925, 132878, 68259, 22033, 78630, 169814, 26122, 74468, 156749, 215947, 39250, 187408, 15394, 59482, 124101, 144681, 150411, 8996, 59931, 113696, 17481, 676, 86964, 170130, 40149, 66214, 14881, 177414, 111617, 177152, 209920, 119300]

def B1878 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1878 : coverage (radices P1878.kinds) P1878.rules W1878 ||| exceptions B1878 = Slice.ones (radices P1878.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1879 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1879 : List ℕ := [123588, 68259, 169814, 132365, 219523, 59482, 109797, 144681, 178498, 35925, 86708, 76187, 27148, 222728, 169494, 215947, 38742, 78694, 218497, 14881, 39579, 74468, 124101, 49259, 113184, 15394, 26122, 148873, 176966, 75574, 52328, 132878, 178562, 150637, 112962, 69790, 82678, 184960]

def B1879 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1879 : coverage (radices P1879.kinds) P1879.rules W1879 ||| exceptions B1879 = Slice.ones (radices P1879.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1880 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1880 : List ℕ := [34899, 109797, 218497, 132365, 169814, 66214, 215947, 123588, 178498, 51307, 86708, 145198, 132878, 124101, 84915, 219523, 35925, 176966, 60637, 144681, 35483, 26706, 88739, 39579, 148342, 177686, 150637, 9481, 13577, 156877, 21156, 48173, 51546, 4756, 88627, 18514]

def B1880 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1880 : coverage (radices P1880.kinds) P1880.rules W1880 ||| exceptions B1880 = Slice.ones (radices P1880.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1881 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1881 : List ℕ := [34899, 109797, 215947, 169814, 144681, 66214, 132365, 178498, 124101, 219523, 51307, 86708, 145262, 26122, 22033, 44253, 153009, 70366, 176966, 132878, 223771, 1289, 6482, 9441, 55955, 105709, 123588, 207259, 35941, 2130, 70318, 186770, 18506, 88627, 24650, 14881, 158797, 79398, 8481, 15394, 56243]

def B1881 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1881 : coverage (radices P1881.kinds) P1881.rules W1881 ||| exceptions B1881 = Slice.ones (radices P1881.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1882 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1882 : List ℕ := [178498, 132878, 124101, 34899, 215947, 66214, 35925, 123588, 68259, 176966, 132365, 214409, 40149, 218497, 149326, 219523, 9505, 90844, 86708, 23572, 15394, 156749, 51563, 185910, 170130, 223771, 76699, 113709, 25612, 25801, 219139, 13156, 55827, 78630, 158797, 18506, 92187, 16458]

def B1882 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1882 : coverage (radices P1882.kinds) P1882.rules W1882 ||| exceptions B1882 = Slice.ones (radices P1882.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1883 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1883 : List ℕ := [123588, 68259, 132365, 218497, 176966, 34899, 109797, 59482, 86708, 76707, 144681, 219651, 40149, 149326, 169814, 125957, 148873, 219523, 107236, 23572, 27148, 18506, 70300, 66214, 132878, 70366, 51563, 190530, 177670, 35925, 140725, 156877, 7378, 208088, 4948, 60637, 178498, 119428, 20756, 218305, 184960]

def B1883 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1883 : coverage (radices P1883.kinds) P1883.rules W1883 ||| exceptions B1883 = Slice.ones (radices P1883.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1884 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1884 : List ℕ := [34899, 123588, 132365, 219523, 176966, 66214, 215947, 169814, 109797, 59482, 86708, 215451, 144681, 168822, 103661, 60525, 15394, 18514, 26122, 76187, 88731, 13609, 38125, 148342, 70390, 27148, 23073, 139569, 181104, 26706, 182658, 134253, 51547, 185878, 168678, 113184, 144905]

def B1884 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1884 : coverage (radices P1884.kinds) P1884.rules W1884 ||| exceptions B1884 = Slice.ones (radices P1884.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1885 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1885 : List ℕ := [123588, 132365, 169814, 219523, 86708, 35925, 176966, 215947, 68259, 109797, 144681, 59482, 140717, 178498, 132878, 124101, 125989, 218113, 55443, 4772, 206025, 78630, 219659, 148873, 51290, 219675, 218497, 40085, 177686, 185878, 51539, 103236, 26122, 34965, 186294]

def B1885 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1885 : coverage (radices P1885.kinds) P1885.rules W1885 ||| exceptions B1885 = Slice.ones (radices P1885.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1886 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1886 : List ℕ := [123588, 68259, 176966, 35925, 219523, 132878, 59482, 215947, 86708, 169814, 103661, 144681, 70326, 109605, 51547, 148342, 125997, 76187, 15394, 14881, 150637, 74468, 219659, 55963, 218497, 125989, 75574, 219203, 60525, 182658, 4772, 66214, 103236, 13842]

def B1886 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1886 : coverage (radices P1886.kinds) P1886.rules W1886 ||| exceptions B1886 = Slice.ones (radices P1886.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1887 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1887 : List ℕ := [176966, 132365, 86708, 219523, 34899, 123588, 169814, 215947, 109797, 68259, 35925, 27148, 26122, 148905, 132878, 38125, 22033, 14881, 124101, 149366, 144681, 178178, 76507, 21172, 182198, 74548, 39259, 223752, 223771, 111981, 22545, 39066, 223427, 111428, 148406, 59485, 25612, 1097, 184960, 215627]

def B1887 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1887 : coverage (radices P1887.kinds) P1887.rules W1887 ||| exceptions B1887 = Slice.ones (radices P1887.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1888 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1888 : List ℕ := [123588, 169814, 35925, 144681, 68259, 219523, 176966, 109797, 59482, 215947, 169494, 132878, 215563, 86708, 109605, 148342, 13609, 76187, 38125, 26714, 21172, 124101, 74468, 6482, 223771, 148873, 69788, 181106, 15394, 14881, 39579, 55699, 1289, 39258, 2130, 101477, 184960, 186770, 59738, 8932]

def B1888 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1888 : coverage (radices P1888.kinds) P1888.rules W1888 ||| exceptions B1888 = Slice.ones (radices P1888.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1889 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1889 : List ℕ := [34899, 109797, 86708, 132878, 169814, 218497, 66214, 124101, 178498, 144681, 59482, 215947, 42221, 68259, 123588, 132365, 13577, 3157, 186771, 177718, 158829, 111462, 26706, 60637, 140713, 2131, 35925, 219675, 208093, 1293, 18506, 58605, 13862, 23075]

def B1889 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1889 : coverage (radices P1889.kinds) P1889.rules W1889 ||| exceptions B1889 = Slice.ones (radices P1889.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1890 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1890 : List ℕ := [132365, 169814, 123588, 68259, 59482, 218497, 132878, 178498, 66214, 35925, 219523, 109797, 144745, 14881, 22033, 44253, 222413, 144681, 86708, 111462, 183219, 2131, 26122, 26125, 18506, 38742, 149930, 75185, 219651, 125957, 9441, 224285, 150411, 20625, 34899, 214411, 12578, 18827, 52328, 196747, 165462]

def B1890 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1890 : coverage (radices P1890.kinds) P1890.rules W1890 ||| exceptions B1890 = Slice.ones (radices P1890.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1891 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1891 : List ℕ := [178498, 35925, 144681, 86708, 109797, 218497, 66214, 132878, 59482, 123588, 169814, 215947, 14881, 132365, 34899, 140725, 60637, 22033, 123716, 224285, 219651, 137070, 89011, 79654, 1293, 21140, 218305, 678, 112174, 149611, 9505, 186931, 12577, 169494, 37590, 157517, 70364, 178689]

def B1891 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1891 : coverage (radices P1891.kinds) P1891.rules W1891 ||| exceptions B1891 = Slice.ones (radices P1891.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1892 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1892 : List ℕ := [176966, 59482, 132365, 68259, 123588, 215947, 218497, 35925, 169814, 86708, 109797, 144681, 132878, 178498, 4772, 140713, 55443, 219675, 26122, 15394, 84891, 222413, 77029, 215131, 22033, 14881, 66342, 23572, 27148, 103268, 86964, 51546, 168582, 158829]

def B1892 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1892 : coverage (radices P1892.kinds) P1892.rules W1892 ||| exceptions B1892 = Slice.ones (radices P1892.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1893 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1893 : List ℕ := [123588, 68259, 178498, 59482, 215947, 132365, 144681, 35925, 218497, 86708, 169814, 109797, 140585, 70326, 215131, 26122, 22033, 23572, 27148, 136054, 79670, 177686, 111430, 103656, 38126, 55963, 186771, 70372, 107781, 9609, 223298, 18514, 103040, 184963]

def B1893 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1893 : coverage (radices P1893.kinds) P1893.rules W1893 ||| exceptions B1893 = Slice.ones (radices P1893.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1894 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1894 : List ℕ := [144681, 219523, 35925, 109797, 66214, 178498, 132365, 123588, 215947, 59482, 169814, 70300, 215451, 21172, 42221, 13609, 51562, 86708, 9505, 134229, 26122, 182674, 27148, 219675, 103268, 206017, 178038, 88451, 34899, 168630, 158805, 18546, 67382]

def B1894 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1894 : coverage (radices P1894.kinds) P1894.rules W1894 ||| exceptions B1894 = Slice.ones (radices P1894.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1895 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1895 : List ℕ := [144681, 219523, 35925, 66214, 176966, 109797, 59482, 86708, 124101, 132878, 169814, 215947, 68259, 34899, 132365, 144745, 84379, 14881, 219675, 182610, 42221, 27148, 26642, 12577, 26122, 9633, 51546, 89011, 206041, 109805, 182386, 23572, 12553, 22033, 109344, 9609]

def B1895 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1895 : coverage (radices P1895.kinds) P1895.rules W1895 ||| exceptions B1895 = Slice.ones (radices P1895.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1896 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1896 : List ℕ := [144681, 59482, 86708, 219523, 124101, 176966, 68259, 35925, 132878, 215947, 107757, 169814, 51290, 206217, 140585, 103140, 70300, 21156, 169494, 13577, 182610, 51562, 109797, 219675, 109605, 140713, 109805, 26122, 27148, 88475, 182706, 4964, 21705, 9417, 125997]

def B1896 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1896 : coverage (radices P1896.kinds) P1896.rules W1896 ||| exceptions B1896 = Slice.ones (radices P1896.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1897 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1897 : List ℕ := [34899, 124101, 132878, 86708, 178498, 215947, 144681, 109797, 68259, 218497, 169814, 47466, 26122, 16458, 21172, 59482, 86964, 78694, 35925, 15394, 182706, 137070, 132365, 207256, 8481, 14881, 27148, 44253, 66214, 103276, 205209, 219139, 107829, 206049, 35491, 4820, 136030, 58461, 68387]

def B1897 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1897 : coverage (radices P1897.kinds) P1897.rules W1897 ||| exceptions B1897 = Slice.ones (radices P1897.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1898 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1898 : List ℕ := [144681, 35925, 178498, 215947, 123588, 66214, 132365, 59482, 169814, 86708, 13609, 218497, 21172, 109797, 26714, 140721, 215563, 70364, 51562, 109605, 34899, 169494, 60637, 144942, 4756, 26122, 89011, 141105, 105704, 27148, 103276, 78694, 219651, 136030, 177670, 163990, 67342, 170640, 18506, 35491]

def B1898 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1898 : coverage (radices P1898.kinds) P1898.rules W1898 ||| exceptions B1898 = Slice.ones (radices P1898.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1899 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1899 : List ℕ := [144681, 219523, 109797, 34899, 66214, 176966, 123588, 169814, 132365, 215947, 42221, 86708, 59482, 136054, 26122, 22033, 219659, 15394, 23572, 215963, 35949, 88739, 182674, 90852, 35491, 145206, 27148, 125997, 103236, 103656, 201920, 69788, 182128, 125989, 177998, 171152]

def B1899 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1899 : coverage (radices P1899.kinds) P1899.rules W1899 ||| exceptions B1899 = Slice.ones (radices P1899.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 4 marks, 1 runs, 268912 normalized boundary assignments -/
def P1900 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1900 : List ℕ := [218497, 109797, 144681, 34899, 178498, 68259, 123588, 132365, 59482, 215947, 21172, 169814, 107821, 86708, 215563, 42413, 169494, 26714, 135926, 13609, 140713, 42285, 168630, 109605, 47442, 182610, 84379, 88731, 79670, 199307, 103140, 144777, 60461, 25316, 9449]

def B1900 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1900 : coverage (radices P1900.kinds) P1900.rules W1900 ||| exceptions B1900 = Slice.ones (radices P1900.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1901 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1901 : List ℕ := [164486, 47450, 201928, 198723, 174480, 153001, 136054, 10001, 84379, 90868, 99589, 42221, 115552, 19362, 6796, 154665, 113189, 206025, 54803, 177410, 107821, 1290, 185734, 185010, 145230]

def B1901 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1901 : coverage (radices P1901.kinds) P1901.rules W1901 ||| exceptions B1901 = Slice.ones (radices P1901.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1902 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1902 : List ℕ := [164486, 47450, 201928, 198723, 115552, 42221, 153001, 174480, 90868, 99589, 84379, 136054, 205505, 181634, 104772, 13578, 182674, 6796, 144246, 206025, 35485, 10001, 107821, 156877, 54803, 70390, 184961]

def B1902 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1902 : coverage (radices P1902.kinds) P1902.rules W1902 ||| exceptions B1902 = Slice.ones (radices P1902.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1903 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1903 : List ℕ := [198723, 153001, 115552, 99589, 90868, 174480, 201928, 47450, 164486, 84379, 42221, 10001, 218635, 91700, 19554, 205529, 104812, 6796, 84899, 206025, 87603, 215131, 179218, 191026, 6820, 201560]

def B1903 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1903 : coverage (radices P1903.kinds) P1903.rules W1903 ||| exceptions B1903 = Slice.ones (radices P1903.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1904 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1904 : List ℕ := [198723, 6796, 164486, 10001, 47450, 42221, 201928, 215131, 153001, 91700, 134230, 115552, 88475, 19554, 137038, 99589, 168630, 84899, 90868, 190986, 51539, 116136, 205537, 178722, 84379, 21156, 103264]

def B1904 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1904 : coverage (radices P1904.kinds) P1904.rules W1904 ||| exceptions B1904 = Slice.ones (radices P1904.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1905 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1905 : List ℕ := [198723, 153001, 201928, 164486, 47450, 115552, 174480, 90868, 107821, 156749, 168630, 91700, 10001, 19042, 154665, 177158, 84379, 219139, 5772, 51027, 70374, 13578, 99589, 209729, 134254, 55699]

def B1905 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1905 : coverage (radices P1905.kinds) P1905.rules W1905 ||| exceptions B1905 = Slice.ones (radices P1905.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1906 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1906 : List ℕ := [198723, 6796, 164486, 47450, 115552, 42221, 153001, 201928, 90868, 174480, 91700, 215131, 99589, 10001, 88475, 137038, 19554, 47642, 51539, 58605, 134254, 5964, 144241, 171030, 217793, 117664, 104768]

def B1906 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1906 : coverage (radices P1906.kinds) P1906.rules W1906 ||| exceptions B1906 = Slice.ones (radices P1906.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1907 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1907 : List ℕ := [21121, 104796, 144230, 58570, 88467, 179242, 205553, 142245, 26692, 125469, 72918, 181674, 218673, 35469, 104988, 218675, 51018, 149321, 120340, 91340, 104792, 1292]

def B1907 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1907 : coverage (radices P1907.kinds) P1907.rules W1907 ||| exceptions B1907 = Slice.ones (radices P1907.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1908 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1908 : List ℕ := [21121, 104796, 58570, 142245, 179242, 67347, 205553, 88468, 144230, 125469, 13570, 51019, 181672, 218673, 26692, 58573, 142241, 72918, 111878, 148906, 184964]

def B1908 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1908 : coverage (radices P1908.kinds) P1908.rules W1908 ||| exceptions B1908 = Slice.ones (radices P1908.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1909 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1909 : List ℕ := [205553, 13570, 88467, 58573, 104796, 144230, 181674, 21121, 51019, 125468, 26692, 72918, 218673, 142245, 179242, 10017, 86772, 59738, 79150, 60618, 158797]

def B1909 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1909 : coverage (radices P1909.kinds) P1909.rules W1909 ||| exceptions B1909 = Slice.ones (radices P1909.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1910 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1910 : List ℕ := [21121, 58570, 104796, 179246, 88467, 144225, 218675, 26692, 181674, 72918, 125468, 35469, 13570, 141721, 218673, 67347, 134246, 103268, 183338, 180912, 181640, 170384, 205536, 152961]

def B1910 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1910 : coverage (radices P1910.kinds) P1910.rules W1910 ||| exceptions B1910 = Slice.ones (radices P1910.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1911 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1911 : List ℕ := [205553, 13570, 144230, 58573, 88467, 125468, 179246, 142245, 26692, 181674, 51019, 218673, 72918, 104796, 219203, 51058, 8993, 70956, 120340, 21121, 66278, 201960]

def B1911 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1911 : coverage (radices P1911.kinds) P1911.rules W1911 ||| exceptions B1911 = Slice.ones (radices P1911.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1912 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1912 : List ℕ := [205553, 88467, 13570, 125468, 134246, 51019, 181674, 144225, 58573, 179246, 104796, 72918, 26692, 218673, 142245, 70892, 35469, 177578, 21121, 105116, 144230, 10033, 103952]

def B1912 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1912 : coverage (radices P1912.kinds) P1912.rules W1912 ||| exceptions B1912 = Slice.ones (radices P1912.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1913 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1913 : List ℕ := [209601, 17674, 55635, 92572, 172720, 138350, 100901, 6228, 121156, 8865, 157069, 46314, 202840, 189826, 152433, 166934, 83763, 66278, 99596]

def B1913 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1913 : coverage (radices P1913.kinds) P1913.rules W1913 ||| exceptions B1913 = Slice.ones (radices P1913.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1914 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1914 : List ℕ := [209601, 17674, 55635, 92572, 172720, 138350, 100901, 6228, 189826, 121156, 8865, 78566, 116008, 202840, 43677, 198155, 152433, 33446, 124164, 21169, 176770]

def B1914 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1914 : coverage (radices P1914.kinds) P1914.rules W1914 ||| exceptions B1914 = Slice.ones (radices P1914.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1915 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1915 : List ℕ := [8865, 121156, 166934, 46314, 202840, 157069, 209601, 83763, 189826, 6228, 152433, 198155, 172720, 116008, 18186, 78566, 11361, 43677, 48362, 134029, 136622]

def B1915 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1915 : coverage (radices P1915.kinds) P1915.rules W1915 ||| exceptions B1915 = Slice.ones (radices P1915.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1916 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1916 : List ℕ := [8865, 189826, 6228, 78566, 152433, 116008, 198155, 43677, 46314, 121156, 17674, 157069, 83763, 202840, 166934, 99597, 10033, 18522, 55635, 205505, 190986]

def B1916 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1916 : coverage (radices P1916.kinds) P1916.rules W1916 ||| exceptions B1916 = Slice.ones (radices P1916.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1917 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1917 : List ℕ := [8865, 121156, 46314, 158605, 166934, 83763, 202840, 17674, 190850, 209601, 152433, 138350, 172720, 92572, 100901, 119620, 55123, 6228, 116008, 6812]

def B1917 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1917 : coverage (radices P1917.kinds) P1917.rules W1917 ||| exceptions B1917 = Slice.ones (radices P1917.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1918 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1918 : List ℕ := [8865, 46314, 121156, 157069, 202840, 83763, 166934, 17674, 189826, 6228, 209601, 92572, 100901, 138350, 45890, 172720, 116008, 60058, 140145, 198155, 215560]

def B1918 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1918 : coverage (radices P1918.kinds) P1918.rules W1918 ||| exceptions B1918 = Slice.ones (radices P1918.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1919 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1919 : List ℕ := [176966, 34899, 219523, 132365, 123588, 66214, 22033, 14882, 103660, 52330, 170320, 86708, 144686, 207256, 59485, 171222, 17802, 39259, 164534, 25804, 107821, 103044]

def B1919 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1919 : coverage (radices P1919.kinds) P1919.rules W1919 ||| exceptions B1919 = Slice.ones (radices P1919.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1920 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1920 : List ℕ := [176966, 132365, 219523, 66214, 124101, 34899, 26124, 22033, 144681, 103660, 59482, 86707, 207257, 72348, 15394, 189634, 214408, 104772, 107237, 13153, 217729, 103104]

def B1920 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1920 : coverage (radices P1920.kinds) P1920.rules W1920 ||| exceptions B1920 = Slice.ones (radices P1920.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1921 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1921 : List ℕ := [34899, 124101, 132365, 176966, 14882, 66214, 219523, 27148, 52330, 103660, 86708, 141105, 207257, 23569, 171222, 144686, 59482, 22036, 14089, 134222, 25802, 8929, 144246]

def B1921 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1921 : coverage (radices P1921.kinds) P1921.rules W1921 ||| exceptions B1921 = Slice.ones (radices P1921.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1922 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1922 : List ℕ := [34899, 124101, 66214, 141105, 219523, 22036, 176966, 132365, 27146, 214408, 103660, 59482, 107232, 50602, 144681, 15394, 109477, 27148, 164534, 42221, 88475, 120340]

def B1922 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1922 : coverage (radices P1922.kinds) P1922.rules W1922 ||| exceptions B1922 = Slice.ones (radices P1922.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1923 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1923 : List ℕ := [34899, 124101, 66214, 176966, 132365, 219523, 23569, 14882, 52330, 107232, 170320, 86708, 207257, 214923, 71836, 138606, 181104, 206025, 105704, 144681, 146478, 11489, 103040]

def B1923 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1923 : coverage (radices P1923.kinds) P1923.rules W1923 ||| exceptions B1923 = Slice.ones (radices P1923.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1924 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1924 : List ℕ := [34899, 176966, 124101, 207257, 66214, 22036, 132365, 219523, 15393, 52330, 86708, 170320, 181104, 59482, 215427, 86771, 214216, 141105, 103268, 27148, 51547]

def B1924 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1924 : coverage (radices P1924.kinds) P1924.rules W1924 ||| exceptions B1924 = Slice.ones (radices P1924.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1925 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1925 : List ℕ := [211459, 174514, 153013, 201945, 148302, 89011, 17228, 75550, 121861, 60637, 67683, 39250, 134221, 189958, 74468, 55955, 140721, 38101, 145262, 186754, 676, 107813, 185014, 90846, 115564, 85108, 23188, 177670, 113156]

def B1925 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1925 : coverage (radices P1925.kinds) P1925.rules W1925 ||| exceptions B1925 = Slice.ones (radices P1925.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1926 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1926 : List ℕ := [13569, 88467, 134245, 35467, 144230, 74484, 189966, 67350, 201961, 21124, 121877, 75574, 26714, 115572, 215627, 44261, 179242, 104792, 222409, 218113, 26690, 223771, 100104, 210947, 186770, 84876, 16492, 83340, 207579, 174490]

def B1926 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1926 : coverage (radices P1926.kinds) P1926.rules W1926 ||| exceptions B1926 = Slice.ones (radices P1926.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1927 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1927 : List ℕ := [210947, 38061, 188934, 10522, 82868, 155029, 136553, 47971, 43226, 119813, 132686, 1161, 612, 178178, 150957, 39579, 17012, 74484, 149326, 209921, 91854, 6290, 88451, 214089, 156230, 148877, 2130, 17513]

def B1927 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1927 : coverage (radices P1927.kinds) P1927.rules W1927 ||| exceptions B1927 = Slice.ones (radices P1927.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1928 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1928 : List ℕ := [178498, 35925, 144681, 86708, 215947, 123588, 157198, 66214, 39251, 218497, 80419, 59482, 109797, 132365, 150637, 182134, 74486, 1289, 185014, 111428, 207771, 111877, 105709, 223299]

def B1928 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1928 : coverage (radices P1928.kinds) P1928.rules W1928 ||| exceptions B1928 = Slice.ones (radices P1928.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1929 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1929 : List ℕ := [210438, 136044, 191493, 121347, 42201, 84402, 60637, 145262, 2147, 79654, 185745, 117291, 1293, 90844, 84915, 654, 80290, 54481, 134221, 35155, 173493, 168598, 201438, 222405, 3157, 156492, 223322, 112962]

def B1929 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1929 : coverage (radices P1929.kinds) P1929.rules W1929 ||| exceptions B1929 = Slice.ones (radices P1929.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1930 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1930 : List ℕ := [99589, 137038, 90868, 153001, 47450, 84899, 44245, 223298, 185012, 206025, 201414, 42217, 121379, 191509, 1806, 158829, 2699, 3173, 198723, 84378, 173445, 55963, 66342, 111873, 166019, 51538, 218113]

def B1930 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1930 : coverage (radices P1930.kinds) P1930.rules W1930 ||| exceptions B1930 = Slice.ones (radices P1930.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1931 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1931 : List ℕ := [120835, 167061, 46441, 92378, 209414, 152500, 189445, 71414, 2323, 1165, 614, 150347, 38614, 142765, 136052, 77221, 178178, 2723, 218113, 109861, 51538, 221764, 55443, 68387, 103268, 145270, 3349, 176646, 26186, 217603, 169094]

def B1931 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1931 : coverage (radices P1931.kinds) P1931.rules W1931 ||| exceptions B1931 = Slice.ones (radices P1931.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1932 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1932 : List ℕ := [209606, 166933, 121155, 92570, 46313, 152436, 100899, 189829, 678, 17672, 135276, 38742, 103276, 42201, 84402, 117099, 172213, 198158, 158797, 149931, 14118, 140725, 55635]

def B1932 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1932 : coverage (radices P1932.kinds) P1932.rules W1932 ||| exceptions B1932 = Slice.ones (radices P1932.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1933 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1933 : List ℕ := [210113, 55635, 101413, 190850, 78566, 137070, 25228, 119620, 142453, 165398, 21777, 103276, 215563, 71454, 223322, 144809, 10913, 14434, 93084, 206041, 51883, 158797, 3157, 112962, 68003, 176774, 86772, 26698]

def B1933 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1933 : coverage (radices P1933.kinds) P1933.rules W1933 ||| exceptions B1933 = Slice.ones (radices P1933.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1934 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1934 : List ℕ := [178498, 215947, 66214, 124101, 144681, 60509, 169814, 109797, 34899, 21905, 25292, 132878, 70302, 144238, 219523, 222401, 182706, 35925, 103276, 150645, 1297, 219651, 186770, 184966, 34069]

def B1934 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1934 : coverage (radices P1934.kinds) P1934.rules W1934 ||| exceptions B1934 = Slice.ones (radices P1934.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1935 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1935 : List ℕ := [99589, 137038, 90868, 44245, 84899, 47450, 153001, 199243, 169622, 158829, 131702, 142765, 14610, 21641, 123396, 206025, 190466, 209921, 198723, 52059, 33965, 111430, 182674, 166019, 217604, 103268, 112642]

def B1935 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1935 : coverage (radices P1935.kinds) P1935.rules W1935 ||| exceptions B1935 = Slice.ones (radices P1935.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1936 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1936 : List ℕ := [164486, 47450, 124101, 84899, 132365, 107757, 137038, 90868, 219523, 34899, 176966, 153001, 70324, 206025, 99589, 182610, 51291, 198723, 113701, 140557, 140585, 123588, 103236]

def B1936 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1936 : coverage (radices P1936.kinds) P1936.rules W1936 ||| exceptions B1936 = Slice.ones (radices P1936.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1937 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1937 : List ℕ := [164486, 47450, 84899, 132365, 123588, 140585, 86708, 44245, 215947, 137038, 34899, 90868, 178498, 218497, 4772, 99589, 70326, 177686, 153001, 13838, 219675, 199307]

def B1937 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1937 : coverage (radices P1937.kinds) P1937.rules W1937 ||| exceptions B1937 = Slice.ones (radices P1937.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1938 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1938 : List ℕ := [144681, 84899, 59482, 164486, 137038, 90868, 218497, 34899, 132365, 109805, 178498, 44245, 66214, 198723, 168822, 123588, 68251, 153001, 18506, 51538, 42205, 13601]

def B1938 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1938 : coverage (radices P1938.kinds) P1938.rules W1938 ||| exceptions B1938 = Slice.ones (radices P1938.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1939 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1939 : List ℕ := [144681, 84899, 34899, 137038, 86708, 109797, 47450, 218497, 199307, 168822, 125997, 132918, 99589, 25316, 164486, 68251, 51290, 21929, 144950, 13577, 68259, 215451, 44245, 9417]

def B1939 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1939 : coverage (radices P1939.kinds) P1939.rules W1939 ||| exceptions B1939 = Slice.ones (radices P1939.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1940 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1940 : List ℕ := [144681, 84899, 123588, 47450, 169814, 66230, 219523, 44245, 153001, 198723, 132878, 68259, 60525, 90868, 137038, 168630, 99589, 215451, 13577, 103140, 206017, 123396]

def B1940 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1940 : coverage (radices P1940.kinds) P1940.rules W1940 ||| exceptions B1940 = Slice.ones (radices P1940.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1941 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1941 : List ℕ := [144681, 84899, 59482, 86708, 44245, 178498, 137038, 198723, 70308, 153001, 125989, 9481, 90868, 219659, 101477, 168630, 132365, 206209, 206217, 125997, 26706, 47514, 182594]

def B1941 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1941 : coverage (radices P1941.kinds) P1941.rules W1941 ||| exceptions B1941 = Slice.ones (radices P1941.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1942 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1942 : List ℕ := [14594, 33933, 131686, 71382, 52043, 142757, 25156, 67859, 123909, 217139, 183720, 144745, 150637, 39579, 75510, 148086, 108824, 178178, 21633, 111460, 6290, 87990, 43739]

def B1942 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1942 : coverage (radices P1942.kinds) P1942.rules W1942 ||| exceptions B1942 = Slice.ones (radices P1942.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1943 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1943 : List ℕ := [21124, 101413, 58573, 55635, 210153, 71446, 157069, 78566, 165398, 51851, 26690, 144230, 88467, 119668, 138349, 215563, 190874, 142437, 124173, 6226, 202843, 13569, 12964, 25220, 132942, 86724]

def B1943 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1943 : coverage (radices P1943.kinds) P1943.rules W1943 ||| exceptions B1943 = Slice.ones (radices P1943.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1944 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1944 : List ℕ := [21124, 165398, 78566, 157069, 55635, 199179, 26690, 190874, 144230, 210113, 71446, 58573, 142437, 88467, 124173, 119668, 35467, 79145, 219219, 100110, 213099, 181672, 214251, 168110, 144809, 86772, 91405]

def B1944 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1944 : coverage (radices P1944.kinds) P1944.rules W1944 ||| exceptions B1944 = Slice.ones (radices P1944.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1945 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1945 : List ℕ := [13569, 165398, 157069, 88467, 142437, 119668, 58573, 144230, 21124, 190874, 199179, 78566, 55635, 71446, 206065, 26714, 51851, 210153, 124173, 219699, 215155, 119620, 51891, 169494, 21761, 18538]

def B1945 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1945 : coverage (radices P1945.kinds) P1945.rules W1945 ||| exceptions B1945 = Slice.ones (radices P1945.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1946 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1946 : List ℕ := [13569, 101413, 55635, 157069, 78566, 88467, 165398, 26690, 142437, 119668, 58573, 71446, 168630, 190874, 21172, 215131, 51851, 144809, 144230, 169494, 21124, 109605, 210153, 199179, 13609]

def B1946 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1946 : coverage (radices P1946.kinds) P1946.rules W1946 ||| exceptions B1946 = Slice.ones (radices P1946.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1947 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1947 : List ℕ := [13569, 101413, 58573, 88467, 144230, 21124, 165398, 71446, 157069, 35467, 210153, 55635, 190874, 78566, 219219, 142437, 119620, 215755, 215563, 172720, 108405, 99597, 125468, 104792, 14402, 171024, 176806, 8497]

def B1947 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1947 : coverage (radices P1947.kinds) P1947.rules W1947 ||| exceptions B1947 = Slice.ones (radices P1947.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 2 marks, 2 runs, 67228 normalized boundary assignments -/
def P1948 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3), (5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1948 : List ℕ := [210113, 55635, 134245, 88467, 13569, 101413, 58573, 190850, 71446, 176806, 119668, 157069, 51851, 26690, 144230, 78566, 165398, 124173, 199179, 142437, 21124, 219219, 190874, 210153]

def B1948 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1948 : coverage (radices P1948.kinds) P1948.rules W1948 ||| exceptions B1948 = Slice.ones (radices P1948.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1949 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1949 : List ℕ := [18508, 173490, 47467, 649, 84404, 93406, 38101, 154549, 221896, 9506, 137065, 201433, 144238, 58586, 210435, 117100, 3154, 121348, 53907, 136041, 44250, 221897, 181680, 2148, 112992, 77046, 150445, 218649, 111877, 88499, 148297, 38747, 1804, 112996, 150638, 111424, 148877, 189974, 113701, 125445, 103276, 113197, 2145]

def B1949 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1949 : coverage (radices P1949.kinds) P1949.rules W1949 ||| exceptions B1949 = Slice.ones (radices P1949.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1950 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1950 : List ℕ := [2148, 173490, 148297, 90846, 42202, 55957, 84916, 673, 191494, 47467, 152981, 222745, 88499, 9506, 148302, 137065, 125445, 79651, 84404, 38098, 218627, 3154, 649, 154549, 111872, 60634, 116588, 144238, 76196, 201944, 198728, 1292, 38101, 175026, 46955, 211969, 203993, 164496, 124420, 137577, 39581]

def B1950 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1950 : coverage (radices P1950.kinds) P1950.rules W1950 ||| exceptions B1950 = Slice.ones (radices P1950.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1951 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1951 : List ℕ := [18508, 173490, 47467, 90846, 136041, 9506, 38101, 84404, 154549, 164496, 145257, 203993, 58589, 148302, 76195, 44250, 187446, 190978, 1804, 1297, 210435, 76196, 187442, 150445, 144238, 148297, 150638, 88499, 105004, 1298, 14113, 117100, 113197, 168598, 137065, 17034, 75060, 2724, 201432, 79651, 224449, 223323]

def B1951 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1951 : coverage (radices P1951.kinds) P1951.rules W1951 ||| exceptions B1951 = Slice.ones (radices P1951.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1952 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1952 : List ℕ := [649, 38098, 117100, 90846, 153013, 76195, 1298, 221897, 2148, 187442, 121349, 46955, 202585, 84916, 191494, 210435, 75548, 103272, 55957, 2146, 158798, 203993, 182704, 111428, 206040, 173490, 154549, 148297, 93406, 113196, 164502, 39594, 1804, 145769, 92700, 99616, 41690, 39251, 222401, 84404, 222400]

def B1952 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1952 : coverage (radices P1952.kinds) P1952.rules W1952 ||| exceptions B1952 = Slice.ones (radices P1952.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1953 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1953 : List ℕ := [90870, 47451, 153005, 44242, 201929, 164480, 115556, 198723, 10001, 19554, 99589, 6796, 148337, 38122, 76188, 39251, 179222, 125477, 74470, 154029, 153001, 1290, 26708, 148877, 201433, 173490, 47450, 115552, 134222, 74483, 90868, 91382, 74462, 215105, 137577, 121381]

def B1953 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1953 : coverage (radices P1953.kinds) P1953.rules W1953 ||| exceptions B1953 = Slice.ones (radices P1953.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1954 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1954 : List ℕ := [90870, 47451, 153005, 44242, 201929, 84900, 198723, 181642, 164480, 154005, 10001, 115556, 26714, 201928, 144246, 13610, 26708, 673, 74470, 136049, 99589, 6796, 215131, 125477, 88476, 19554, 174482, 45923, 112964, 182672, 185010, 91342, 13577, 153001, 107821, 219659, 121901, 177686]

def B1954 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1954 : coverage (radices P1954.kinds) P1954.rules W1954 ||| exceptions B1954 = Slice.ones (radices P1954.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1955 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1955 : List ℕ := [47451, 90870, 84900, 153005, 44242, 201929, 164486, 198720, 13089, 174482, 156749, 168630, 99589, 4769, 55443, 75572, 19554, 112964, 184960, 215131, 201928, 18516, 60650, 10001, 115556, 111912, 5772, 206017, 107781, 79667, 2130, 150633, 5777, 88476, 673, 13578, 70374, 23178]

def B1955 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1955 : coverage (radices P1955.kinds) P1955.rules W1955 ||| exceptions B1955 = Slice.ones (radices P1955.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1956 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1956 : List ℕ := [47451, 153005, 90870, 201929, 174482, 198720, 115556, 164486, 84900, 137033, 44242, 120237, 189174, 211291, 99589, 174480, 217729, 181634, 39578, 39251, 42221, 124996, 201928, 211481, 80934, 18516, 87604, 47450, 1804, 214859, 107780, 136398, 148337, 119428, 222408, 75574]

def B1956 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1956 : coverage (radices P1956.kinds) P1956.rules W1956 ||| exceptions B1956 = Slice.ones (radices P1956.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1957 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1957 : List ℕ := [26692, 144225, 88467, 181674, 104796, 205552, 35469, 21121, 58573, 142245, 72918, 44258, 175002, 148342, 13570, 181672, 222729, 39259, 88468, 67347, 218675, 116556, 90822, 175010, 58570, 125469, 152965, 137041, 45891, 179242, 185014, 3153, 83372, 211491, 145769, 211489, 134246, 113704]

def B1957 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1957 : coverage (radices P1957.kinds) P1957.rules W1957 ||| exceptions B1957 = Slice.ones (radices P1957.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1958 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1958 : List ℕ := [26692, 144225, 58570, 88467, 104796, 205553, 134246, 13570, 181672, 84372, 125469, 218675, 38125, 21121, 72918, 179242, 51019, 90854, 99592, 47443, 181674, 205552, 218673, 88452, 76187, 116556, 26690, 137041, 185008, 222409, 83372, 21172, 187410, 79147, 198736, 173450, 113188, 125997]

def B1958 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1958 : coverage (radices P1958.kinds) P1958.rules W1958 ||| exceptions B1958 = Slice.ones (radices P1958.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1959 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1959 : List ℕ := [13570, 88468, 144225, 51019, 205553, 104796, 181672, 72918, 21121, 218675, 58570, 26692, 142245, 179242, 175002, 99592, 116596, 137553, 188934, 84876, 198736, 144230, 125469, 201961, 43738, 181674, 164512, 3153, 154005, 67348, 212001, 58573, 76187, 218673, 189450, 13057, 186368, 145729, 132686]

def B1959 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1959 : coverage (radices P1959.kinds) P1959.rules W1959 ||| exceptions B1959 = Slice.ones (radices P1959.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1960 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1960 : List ℕ := [21121, 104796, 58573, 88467, 144230, 181674, 205553, 142245, 47427, 26692, 72918, 179242, 58570, 148337, 90822, 83340, 120069, 51019, 673, 185008, 125468, 1290, 137561, 88468, 115572, 150638, 2132, 174490, 181672, 125469, 39581, 171050, 144809, 184962, 58051, 67348, 99592, 26690, 222729, 39258]

def B1960 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1960 : coverage (radices P1960.kinds) P1960.rules W1960 ||| exceptions B1960 = Slice.ones (radices P1960.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1961 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1961 : List ℕ := [1162, 221761, 2324, 119813, 210947, 609, 38058, 188934, 76060, 187794, 38611, 74470, 148909, 113508, 148081, 39773, 111912, 21153, 117060, 222923, 223320, 141233, 34963, 2700, 187798, 76059, 15650, 138601, 17996, 11042, 1161, 610, 17481, 186752, 222408, 148086, 2130, 111456, 185474, 38061, 83891, 111621, 26708]

def B1961 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1961 : coverage (radices P1961.kinds) P1961.rules W1961 ||| exceptions B1961 = Slice.ones (radices P1961.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1962 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1962 : List ℕ := [210947, 38061, 188934, 148081, 119813, 76060, 1162, 99104, 113508, 609, 150958, 187794, 2324, 222921, 39251, 39770, 75507, 148877, 74470, 119300, 40146, 166032, 113509, 148873, 223323, 1801, 156230, 11042, 203985, 83892, 185008, 3154, 185474, 187798, 111872, 124928, 17996, 133705, 1292, 217601, 223771, 117580]

def B1962 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1962 : coverage (radices P1962.kinds) P1962.rules W1962 ||| exceptions B1962 = Slice.ones (radices P1962.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1963 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1963 : List ℕ := [112900, 609, 188934, 119813, 1162, 2324, 210947, 148081, 75508, 77222, 38058, 150349, 39251, 222921, 187794, 99104, 184960, 148878, 76060, 113509, 612, 1164, 76059, 149321, 113508, 156749, 39770, 1289, 222923, 7313, 176646, 11554, 76700, 38061, 2322, 209921, 124928, 148086, 17996, 111872, 181170, 185216, 55445, 112896]

def B1963 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1963 : coverage (radices P1963.kinds) P1963.rules W1963 ||| exceptions B1963 = Slice.ones (radices P1963.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1964 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1964 : List ℕ := [112900, 609, 1162, 210947, 119813, 188934, 2324, 148081, 75508, 38058, 150958, 150349, 74470, 166032, 222921, 187794, 39773, 38611, 111877, 124932, 197704, 116076, 150953, 76059, 221761, 1801, 99104, 82868, 223299, 149321, 7313, 17996, 11042, 187798, 43738, 185472, 113508, 190466, 112960, 119812]

def B1964 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1964 : coverage (radices P1964.kinds) P1964.rules W1964 ||| exceptions B1964 = Slice.ones (radices P1964.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1965 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1965 : List ℕ := [17676, 10914, 209603, 189830, 138345, 121157, 198155, 46314, 119620, 202840, 157069, 172720, 116008, 190850, 166934, 210113, 55635, 1812, 18188, 8866, 152433, 100901, 78566, 5905, 222729, 2698, 7250, 76187, 223323, 104300, 2129, 112132, 76188, 26378]

def B1965 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1965 : coverage (radices P1965.kinds) P1965.rules W1965 ||| exceptions B1965 = Slice.ones (radices P1965.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1966 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1966 : List ℕ := [209603, 17676, 10914, 121157, 6225, 189830, 100901, 92572, 78566, 83764, 55635, 172722, 138345, 166934, 209601, 157069, 202840, 198153, 148337, 6228, 116008, 189826, 121156, 8865, 17674, 46314, 172720, 674, 120340, 43677, 1292, 214219]

def B1966 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1966 : coverage (radices P1966.kinds) P1966.rules W1966 ||| exceptions B1966 = Slice.ones (radices P1966.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1967 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1967 : List ℕ := [121157, 18188, 6225, 78566, 8866, 92572, 198155, 210113, 189830, 116008, 152433, 6228, 100901, 43674, 48362, 83763, 189062, 17482, 99168, 158605, 120068, 3153, 38125, 189826, 8865, 211011, 119620, 166930, 39251, 210947, 149321, 186752, 119813, 132494, 55123]

def B1967 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1967 : coverage (radices P1967.kinds) P1967.rules W1967 ||| exceptions B1967 = Slice.ones (radices P1967.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1968 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1968 : List ℕ := [209603, 8866, 152433, 157069, 83764, 138345, 166934, 202840, 121156, 17674, 92572, 78566, 43677, 100901, 189826, 172720, 55637, 209601, 673, 6228, 46314, 214539, 116008, 189062, 206937, 1292, 148342, 101408, 59930, 211267, 165392, 184966, 177414, 132493]

def B1968 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1968 : coverage (radices P1968.kinds) P1968.rules W1968 ||| exceptions B1968 = Slice.ones (radices P1968.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1969 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1969 : List ℕ := [176966, 132365, 219523, 124101, 52330, 26124, 66214, 141105, 23569, 103656, 86708, 34899, 207256, 148337, 79651, 59482, 201433, 153013, 112964, 189126, 136041, 181104, 11170, 18508, 111872, 39259, 15394, 68260, 76187, 144681, 120197, 74486, 4817, 173298, 52333, 187414, 121860, 111877]

def B1969 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1969 : coverage (radices P1969.kinds) P1969.rules W1969 ||| exceptions B1969 = Slice.ones (radices P1969.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1970 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1970 : List ℕ := [176966, 124101, 34899, 219523, 132365, 27146, 72348, 66214, 148337, 107232, 22036, 214408, 144681, 38125, 170320, 173442, 207259, 52330, 7377, 86708, 148342, 59485, 14882, 189126, 90854, 111877, 107821, 27148, 38122, 18516, 168582, 111912, 223299, 51283, 72356, 117060, 132361, 205505, 119429]

def B1970 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1970 : coverage (radices P1970.kinds) P1970.rules W1970 ||| exceptions B1970 = Slice.ones (radices P1970.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1971 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1971 : List ℕ := [176966, 132365, 219523, 15393, 66214, 124101, 59482, 141105, 170320, 22036, 34899, 11490, 214408, 83828, 138473, 107232, 11170, 17484, 119813, 188934, 55445, 123588, 209731, 52330, 218497, 72348, 5969, 76187, 77030, 152245, 181104, 124100, 14882, 121221, 157198, 46379, 38125, 5780, 209408]

def B1971 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1971 : coverage (radices P1971.kinds) P1971.rules W1971 ||| exceptions B1971 = Slice.ones (radices P1971.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1972 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1972 : List ℕ := [176966, 34899, 124101, 207257, 66214, 22036, 181106, 132365, 219523, 59482, 103656, 144681, 18956, 74470, 189062, 72348, 22033, 107236, 39251, 14882, 148877, 38125, 211011, 120197, 5969, 157198, 214409, 165968, 75571, 111872, 221888, 111876, 124996, 189634, 72347, 17929, 217728, 82804, 177414, 120069]

def B1972 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1972 : coverage (radices P1972.kinds) P1972.rules W1972 ||| exceptions B1972 = Slice.ones (radices P1972.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1973 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1973 : List ℕ := [2147, 173493, 654, 91354, 154036, 45929, 117099, 203998, 41689, 79138, 215115, 137068, 1301, 168598, 154548, 46953, 115560, 93402, 107813, 175029, 222404, 185907, 184961, 19530, 111430, 39252, 84914, 223773, 112993, 185876, 84403, 40174, 223300, 218651, 23188, 3158, 42205, 90852, 185745, 125444, 148299, 179254, 70872]

def B1973 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1973 : coverage (radices P1973.kinds) P1973.rules W1973 ||| exceptions B1973 = Slice.ones (radices P1973.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1974 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1974 : List ℕ := [2147, 173493, 41689, 91354, 157772, 203998, 53905, 136046, 117099, 79138, 154548, 88500, 1301, 654, 186755, 145257, 113194, 60634, 222413, 187441, 116587, 222404, 111462, 175029, 83378, 137580, 112993, 221890, 39596, 18504, 185748, 211974, 51059, 222748, 190981, 70366, 19530, 3158, 46954, 185860, 3157, 223757, 14114]

def B1974 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1974 : coverage (radices P1974.kinds) P1974.rules W1974 ||| exceptions B1974 = Slice.ones (radices P1974.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1975 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1975 : List ℕ := [654, 117099, 1301, 154036, 83378, 157772, 203998, 46953, 79138, 175029, 53905, 201438, 2147, 111430, 58589, 187441, 113194, 137068, 186771, 144233, 93402, 9504, 41689, 153012, 100707, 211974, 121348, 116587, 222748, 37550, 223298, 182704, 187060, 1302, 132493, 18504, 113698, 76193, 221890, 213704, 5908, 120321, 3149]

def B1975 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1975 : coverage (radices P1975.kinds) P1975.rules W1975 ||| exceptions B1975 = Slice.ones (radices P1975.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1976 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (1, 3)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1976 : List ℕ := [654, 137580, 1301, 2147, 41689, 83378, 111462, 186771, 222413, 46953, 79138, 154548, 203998, 100451, 91354, 187441, 137068, 173493, 111425, 88500, 197262, 175029, 60634, 157772, 116587, 45929, 75545, 104812, 164502, 150443, 39592, 113194, 75168, 153012, 183410, 37718, 90842, 1302, 141744, 222412, 99621, 5328, 39272, 202584]

def B1976 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1976 : coverage (radices P1976.kinds) P1976.rules W1976 ||| exceptions B1976 = Slice.ones (radices P1976.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1977 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1977 : List ℕ := [201934, 84898, 153004, 99589, 47449, 174485, 198723, 115555, 90866, 164486, 44241, 137036, 58602, 144241, 88476, 19554, 6796, 201438, 173493, 117099, 10001, 157772, 2725, 79138, 185875, 23204, 218633, 113702, 2131, 111913, 211994, 157812, 1803, 107816, 179222, 185905, 179201]

def B1977 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1977 : coverage (radices P1977.kinds) P1977.rules W1977 ||| exceptions B1977 = Slice.ones (radices P1977.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1978 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1978 : List ℕ := [90866, 174485, 201934, 115555, 47449, 137036, 164486, 84898, 153004, 44241, 198723, 99589, 26716, 144246, 111914, 185009, 10001, 58605, 1803, 21156, 88475, 215131, 4768, 134230, 104788, 27746, 35493, 190986, 6792, 153001, 70390, 44240, 111457, 210446, 205504, 158829, 211482]

def B1978 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1978 : coverage (radices P1978.kinds) P1978.rules W1978 ||| exceptions B1978 = Slice.ones (radices P1978.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1979 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1979 : List ℕ := [137036, 174485, 47449, 99589, 84898, 164486, 153004, 201934, 90866, 115555, 44241, 198723, 215131, 185009, 111914, 113702, 26708, 111425, 9480, 88476, 19554, 185875, 144246, 222402, 133709, 74545, 4772, 222732, 223757, 55441, 156781, 111426, 189445, 51539, 2133, 145225]

def B1979 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1979 : coverage (radices P1979.kinds) P1979.rules W1979 ||| exceptions B1979 = Slice.ones (radices P1979.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1980 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1980 : List ℕ := [201934, 47449, 198723, 153004, 84898, 174485, 115555, 44241, 90866, 164486, 137036, 99589, 6796, 144241, 58602, 10001, 88475, 111462, 2131, 189637, 678, 190004, 84059, 158221, 19552, 185009, 209734, 113706, 136054, 113705, 39260, 84379, 172784, 186771, 107776, 9480, 13577, 75569]

def B1980 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1980 : coverage (radices P1980.kinds) P1980.rules W1980 ||| exceptions B1980 = Slice.ones (radices P1980.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1981 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1981 : List ℕ := [26692, 144225, 58573, 181674, 88467, 104796, 205553, 13570, 134246, 51019, 21121, 125469, 88468, 218675, 148338, 179246, 91330, 84874, 166549, 47425, 157788, 4760, 181672, 39248, 111430, 44257, 185011, 206064, 154548, 199758, 117099, 137556, 100131, 113698, 218644, 190989, 113697, 211490]

def B1981 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1981 : coverage (radices P1981.kinds) P1981.rules W1981 ||| exceptions B1981 = Slice.ones (radices P1981.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1982 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1982 : List ℕ := [26692, 144225, 58573, 88467, 181674, 205552, 125469, 13570, 157788, 199766, 79146, 100107, 53937, 144230, 21121, 104796, 179246, 91338, 18512, 153988, 173485, 218673, 39248, 91330, 678, 186772, 117083, 103268, 45889, 72918, 148338, 222410, 3157, 133205, 70892, 215131, 113710, 125466]

def B1982 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1982 : coverage (radices P1982.kinds) P1982.rules W1982 ||| exceptions B1982 = Slice.ones (radices P1982.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1983 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1983 : List ℕ := [104796, 21121, 88467, 58570, 144230, 218675, 179242, 26692, 53937, 189445, 79146, 222413, 157788, 125469, 205553, 166565, 13570, 72918, 45921, 51019, 91330, 154004, 113710, 223756, 84874, 100115, 142245, 58573, 164518, 174488, 39580, 111457, 72916, 55425, 148872, 209414, 1614, 66829]

def B1983 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1983 : coverage (radices P1983.kinds) P1983.rules W1983 ||| exceptions B1983 = Slice.ones (radices P1983.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1984 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1984 : List ℕ := [21121, 88467, 104796, 58570, 144230, 205553, 179242, 142245, 26692, 218675, 72918, 58573, 13570, 39260, 125469, 181672, 157788, 83370, 223756, 164518, 45889, 91330, 51019, 76185, 187409, 212006, 148874, 2131, 153985, 111457, 166541, 111874, 184963, 134229, 22596, 39256, 25861, 40148, 66829]

def B1984 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1984 : coverage (radices P1984.kinds) P1984.rules W1984 ||| exceptions B1984 = Slice.ones (radices P1984.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1985 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1985 : List ℕ := [120835, 189445, 209414, 43225, 152500, 614, 1165, 2323, 80674, 50538, 56465, 157260, 170128, 148083, 71900, 223756, 201414, 173445, 48490, 81186, 76701, 111457, 38062, 117059, 8992, 185876, 75505, 27210, 111918, 186771, 184961, 113697, 92890, 146798, 55443, 17480, 76056, 71412, 46441, 52058, 38612, 103744, 186289, 167061, 182656, 185011, 222277, 111106]

def B1985 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1985 : coverage (radices P1985.kinds) P1985.rules W1985 ||| exceptions B1985 = Slice.ones (radices P1985.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1986 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1986 : List ℕ := [1165, 209414, 2323, 189445, 82866, 614, 120835, 157260, 46441, 43225, 83338, 111462, 56465, 138076, 222413, 170128, 113506, 66342, 155025, 198219, 190469, 222924, 150954, 167062, 111914, 39252, 22161, 223324, 223754, 53939, 209926, 76061, 176641, 100627, 132173, 181640, 185476, 15138, 6288, 146793, 83891, 611, 181170, 33443, 72412]

def B1986 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1986 : coverage (radices P1986.kinds) P1986.rules W1986 ||| exceptions B1986 = Slice.ones (radices P1986.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1987 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1987 : List ℕ := [209414, 2323, 189445, 152497, 120835, 136556, 92378, 17480, 56465, 66342, 80674, 157260, 109413, 22676, 177154, 38056, 186755, 150954, 217601, 124932, 214603, 43225, 171158, 8801, 181168, 38612, 146862, 54929, 158285, 92892, 15649, 166037, 223754, 111874, 132173, 141233, 188930, 209478, 1166, 150346, 185875, 202972, 206937, 221890, 111873, 111425, 176646, 111878, 176770]

def B1987 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1987 : coverage (radices P1987.kinds) P1987.rules W1987 ||| exceptions B1987 = Slice.ones (radices P1987.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1988 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1988 : List ℕ := [209414, 120835, 189445, 92378, 6292, 8992, 187793, 38612, 38056, 148083, 80674, 148872, 614, 222924, 150954, 38062, 111425, 82867, 185476, 219139, 113506, 76061, 123909, 184961, 39772, 176646, 2325, 43225, 92890, 157260, 56465, 197710, 39248, 186755, 221762, 80934, 222405, 153524, 78694, 156684, 167062, 111366, 2131, 75505, 217603, 111105]

def B1988 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1988 : coverage (radices P1988.kinds) P1988.rules W1988 ||| exceptions B1988 = Slice.ones (radices P1988.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1989 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1989 : List ℕ := [209606, 121155, 189829, 17674, 6228, 41625, 81122, 198155, 55633, 158604, 116008, 166934, 92570, 43677, 202840, 152436, 46313, 172720, 166549, 111462, 83763, 222732, 1293, 148906, 113705, 173493, 103276, 223325, 74465, 222410, 211009, 219204, 184961]

def B1989 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1989 : coverage (radices P1989.kinds) P1989.rules W1989 ||| exceptions B1989 = Slice.ones (radices P1989.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1990 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1990 : List ℕ := [209606, 189829, 121155, 17674, 46313, 8864, 157068, 152433, 100901, 202844, 92570, 172720, 55635, 138350, 78562, 6228, 116008, 83763, 43677, 87860, 166413, 43673, 116011, 55121, 176774, 8865, 202840, 216170, 66830, 209601, 174749]

def B1990 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1990 : coverage (radices P1990.kinds) P1990.rules W1990 ||| exceptions B1990 = Slice.ones (radices P1990.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1991 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1991 : List ℕ := [209606, 121155, 158604, 8865, 17674, 189829, 6224, 46313, 153460, 83763, 138350, 81122, 100901, 92570, 166934, 55633, 43677, 172720, 202844, 198155, 55121, 186756, 17672, 111426, 222404, 27210, 132173, 140145, 50410, 101155, 81190, 83762, 124162, 176641, 177154]

def B1991 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1991 : coverage (radices P1991.kinds) P1991.rules W1991 ||| exceptions B1991 = Slice.ones (radices P1991.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1992 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1992 : List ℕ := [209606, 189829, 121155, 17674, 46313, 8864, 92572, 6224, 138350, 152436, 43677, 83763, 55121, 100899, 180914, 198155, 78562, 166933, 223300, 116008, 8865, 59930, 202846, 6228, 17672, 184963, 223298, 185876, 184961, 38124, 132494, 144809]

def B1992 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1992 : coverage (radices P1992.kinds) P1992.rules W1992 ||| exceptions B1992 = Slice.ones (radices P1992.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1993 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1993 : List ℕ := [132365, 176966, 34899, 124101, 219524, 14882, 66214, 207257, 181106, 27148, 46377, 80930, 219523, 137580, 56337, 148904, 100131, 92250, 86707, 173493, 52330, 103660, 199758, 119427, 144681, 38120, 59485, 6480, 121219, 86708, 1294, 113705, 175029, 43417, 82802, 203102, 68259, 1803, 166997]

def B1993 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1993 : coverage (radices P1993.kinds) P1993.rules W1993 ||| exceptions B1993 = Slice.ones (radices P1993.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1994 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1994 : List ℕ := [176966, 124101, 219523, 132365, 34899, 66214, 27146, 103660, 54801, 170320, 86708, 144681, 214408, 59482, 186756, 84378, 107232, 144686, 59485, 23569, 181106, 86707, 209734, 136052, 26124, 214410, 119427, 74480, 121219, 111913, 210182, 184961, 6480, 201414, 25805, 223324, 47442, 18250]

def B1994 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1994 : coverage (radices P1994.kinds) P1994.rules W1994 ||| exceptions B1994 = Slice.ones (radices P1994.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1995 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1995 : List ℕ := [176966, 132365, 34899, 219524, 124101, 27146, 66214, 170320, 92250, 54801, 141105, 219523, 111874, 26124, 107232, 152244, 189637, 23569, 214410, 190533, 156876, 76701, 8992, 209414, 55441, 35926, 119428, 77025, 111430, 214408, 186756, 176961, 15394, 111873, 55699, 18251, 6356, 52330, 184964, 2133]

def B1995 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1995 : coverage (radices P1995.kinds) P1995.rules W1995 ||| exceptions B1995 = Slice.ones (radices P1995.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1996 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 0), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1996 : List ℕ := [176966, 34899, 132365, 207257, 86708, 103656, 15393, 219523, 66214, 111874, 189637, 157196, 92250, 6480, 144686, 181106, 223300, 8928, 56337, 141105, 214410, 111430, 136428, 22036, 184961, 76189, 59741, 119491, 17800, 14882, 55697, 165973, 46377, 66211, 222405, 165651, 124996, 74465, 87859]

def B1996 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1996 : coverage (radices P1996.kinds) P1996.rules W1996 ||| exceptions B1996 = Slice.ones (radices P1996.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1997 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1997 : List ℕ := [42197, 136014, 84387, 121388, 191538, 210457, 198723, 90868, 99589, 55979, 9489, 179254, 6796, 79646, 19554, 26708, 51051, 21153, 47450, 164486, 58589, 142261, 153001, 72926, 13578, 10001, 125445, 181682, 218651, 2145, 222747, 121896, 215107, 13585, 186928]

def B1997 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1997 : coverage (radices P1997.kinds) P1997.rules W1997 ||| exceptions B1997 = Slice.ones (radices P1997.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1998 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1998 : List ℕ := [42197, 136014, 117088, 191538, 210457, 198723, 121388, 158837, 99589, 47450, 4748, 181650, 55979, 164486, 88484, 51035, 13578, 10001, 218651, 205529, 27730, 26724, 103272, 134254, 190004, 152969, 35485, 104812, 142261, 218633, 222404, 185905, 70374, 223773, 39576, 113710, 186772, 113697]

def B1998 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1998 : coverage (radices P1998.kinds) P1998.rules W1998 ||| exceptions B1998 = Slice.ones (radices P1998.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P1999 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W1999 : List ℕ := [42197, 84387, 4748, 210457, 121388, 164486, 191538, 158837, 55979, 136014, 99589, 9489, 79646, 19554, 198723, 58589, 115552, 88499, 201928, 12961, 174480, 134254, 89012, 214539, 35485, 177538, 22612, 70366, 47450, 25866, 145769, 60634, 142261, 165270, 15457, 58074]

def B1999 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T1999 : coverage (radices P1999.kinds) P1999.rules W1999 ||| exceptions B1999 = Slice.ones (radices P1999.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2000 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2000 : List ℕ := [84387, 42197, 136014, 210457, 99589, 121388, 4748, 18530, 191538, 164486, 9489, 142261, 72926, 79646, 201928, 174480, 51051, 158837, 55979, 115552, 198723, 153001, 47450, 90868, 104808, 10001, 93404, 201432, 13601, 117864, 208065]

def B2000 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2000 : coverage (radices P2000.kinds) P2000.rules W2000 ||| exceptions B2000 = Slice.ones (radices P2000.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2001 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2001 : List ℕ := [178730, 133221, 70868, 49995, 124444, 208113, 13570, 125469, 72918, 58573, 144230, 21121, 218675, 179246, 2148, 88468, 181674, 104792, 205552, 649, 26692, 108312, 183218, 6828, 47458, 58074, 140725, 198755, 201936, 104284, 53891, 208096, 13569, 58589, 179202]

def B2001 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2001 : coverage (radices P2001.kinds) P2001.rules W2001 ||| exceptions B2001 = Slice.ones (radices P2001.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2002 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2002 : List ℕ := [178730, 70870, 26692, 145761, 124444, 33419, 220209, 218675, 125469, 13570, 70868, 179246, 58058, 142245, 21121, 84403, 42205, 144230, 10017, 51563, 216176, 210433, 2147, 103276, 181674, 39252, 205537, 654, 6804, 104796, 107805, 175024, 157765, 35493]

def B2002 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2002 : coverage (radices P2002.kinds) P2002.rules W2002 ||| exceptions B2002 = Slice.ones (radices P2002.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2003 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2003 : List ℕ := [141729, 66838, 124444, 21121, 33419, 178730, 208113, 133221, 88467, 58573, 218675, 26692, 181674, 144230, 104280, 49994, 170664, 104284, 216176, 70868, 13570, 125469, 179246, 220177, 183210, 88499, 103272, 9505, 25226, 9521, 206936]

def B2003 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2003 : coverage (radices P2003.kinds) P2003.rules W2003 ||| exceptions B2003 = Slice.ones (radices P2003.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2004 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2004 : List ℕ := [33419, 70868, 183210, 141733, 220209, 124444, 13570, 179246, 21121, 88467, 144230, 58573, 205552, 104280, 26692, 104796, 49994, 66838, 170664, 216176, 145257, 205553, 179234, 51019, 125469, 60634, 10657, 104284, 120196, 70892, 21169, 6484, 199307, 88452]

def B2004 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2004 : coverage (radices P2004.kinds) P2004.rules W2004 ||| exceptions B2004 = Slice.ones (radices P2004.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2005 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2005 : List ℕ := [17674, 92572, 8865, 55635, 46314, 138350, 209601, 100901, 189826, 172720, 153457, 6228, 131918, 68003, 81126, 71452, 158605, 179202, 121156, 34005, 60634, 116008, 76196, 51882, 78566, 43677, 125444, 88499, 83763, 220161, 112996, 38747, 77046, 198155, 178690, 3145, 111876]

def B2005 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2005 : coverage (radices P2005.kinds) P2005.rules W2005 ||| exceptions B2005 = Slice.ones (radices P2005.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2006 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2006 : List ℕ := [209601, 17674, 55635, 92572, 138350, 172720, 100901, 8865, 46314, 189826, 121156, 6228, 78566, 83763, 152433, 43677, 206361, 183346, 105004, 157069, 198155, 142449, 148296, 21780, 14433, 169360, 27274, 179206, 71452, 202840, 131918, 125253, 25226, 116008, 38100, 21777, 48362]

def B2006 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2006 : coverage (radices P2006.kinds) P2006.rules W2006 ||| exceptions B2006 = Slice.ones (radices P2006.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2007 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2007 : List ℕ := [8865, 46314, 55635, 157069, 83763, 121156, 166934, 202840, 209601, 93084, 6244, 17674, 172720, 51882, 58581, 153457, 198155, 208089, 68003, 138350, 179202, 71452, 88484, 105004, 189826, 131918, 213707, 182834, 34005, 43677, 145257, 21777, 218651, 181650, 58605, 142257]

def B2007 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2007 : coverage (radices P2007.kinds) P2007.rules W2007 ||| exceptions B2007 = Slice.ones (radices P2007.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2008 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2008 : List ℕ := [8865, 121156, 17674, 6228, 209601, 189826, 55123, 92572, 100901, 138350, 172720, 46314, 158605, 81126, 152433, 198155, 202840, 89012, 116008, 60634, 131918, 34005, 206361, 43677, 179202, 71452, 165270, 14433, 108896, 105004, 17034, 21777, 191386, 142449, 153409, 84403, 205528, 145262]

def B2008 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2008 : coverage (radices P2008.kinds) P2008.rules W2008 ||| exceptions B2008 = Slice.ones (radices P2008.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2009 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2009 : List ℕ := [176966, 34899, 132365, 66214, 22033, 219523, 103660, 15394, 124101, 52138, 112996, 208089, 71516, 27146, 181104, 92252, 142261, 141105, 197259, 91676, 34069, 47658, 214408, 170320, 60506, 148302, 165142, 211969, 134222, 13153, 84403, 124996, 154673, 51051, 18826, 187058, 211456, 206616]

def B2009 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2009 : coverage (radices P2009.kinds) P2009.rules W2009 ||| exceptions B2009 = Slice.ones (radices P2009.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2010 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2010 : List ℕ := [132365, 176966, 34899, 22036, 219523, 66214, 124101, 141105, 72348, 15394, 181104, 59482, 27146, 103660, 208089, 131726, 142261, 2147, 214408, 104300, 178690, 34069, 211969, 165142, 107232, 71516, 201432, 187441, 87603, 52138, 67683, 198411, 145193, 3158, 86705, 51563, 218497, 105132, 103656, 14114, 2699]

def B2010 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2010 : coverage (radices P2010.kinds) P2010.rules W2010 ||| exceptions B2010 = Slice.ones (radices P2010.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2011 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2011 : List ℕ := [34899, 132365, 176966, 66214, 219523, 22033, 124101, 15393, 52330, 103660, 27146, 86708, 207256, 58578, 142261, 144686, 104300, 183410, 107232, 72348, 59485, 89012, 144201, 208089, 165142, 214408, 145193, 14882, 197259, 6484, 183218, 177410, 157773, 105704, 70366, 217729, 34579, 209737, 125477]

def B2011 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2011 : coverage (radices P2011.kinds) P2011.rules W2011 ||| exceptions B2011 = Slice.ones (radices P2011.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2012 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2012 : List ℕ := [34899, 124101, 66214, 141105, 219523, 15393, 181106, 176966, 132365, 72348, 22036, 58586, 52330, 108965, 27146, 144681, 197259, 206617, 51051, 166998, 89012, 59485, 99605, 123596, 198755, 169168, 86707, 131726, 105132, 67363, 141745, 137070, 60506, 47658, 104296, 88500, 101477, 170326, 68686, 41717]

def B2012 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2012 : coverage (radices P2012.kinds) P2012.rules W2012 ||| exceptions B2012 = Slice.ones (radices P2012.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2013 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2013 : List ℕ := [26692, 181674, 88467, 99589, 144225, 205552, 104796, 58570, 201928, 164486, 47450, 115552, 198723, 153001, 141717, 70390, 179246, 10001, 42189, 13570, 50019, 90868, 125469, 21124, 51539, 6796, 136038, 145753, 218673, 45938, 21156, 112136, 190002, 177678]

def B2013 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2013 : coverage (radices P2013.kinds) P2013.rules W2013 ||| exceptions B2013 = Slice.ones (radices P2013.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2014 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2014 : List ℕ := [198723, 144225, 58573, 104796, 88467, 181674, 205553, 164486, 201928, 26692, 115552, 51539, 47450, 90868, 21121, 140717, 99589, 174480, 134246, 51019, 13570, 153001, 70374, 215131, 72918, 140685, 179246, 27730, 121900, 58098, 145753, 218635, 47442, 210441]

def B2014 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2014 : coverage (radices P2014.kinds) P2014.rules W2014 ||| exceptions B2014 = Slice.ones (radices P2014.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2015 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2015 : List ℕ := [21121, 104796, 144230, 198723, 174480, 58570, 181674, 99589, 88468, 201928, 179246, 19554, 205553, 26692, 125469, 47450, 70374, 136054, 13570, 153001, 51539, 90868, 140685, 218673, 164486, 50019, 10001, 141717, 115552, 6796, 215587, 49843, 173480]

def B2015 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2015 : coverage (radices P2015.kinds) P2015.rules W2015 ||| exceptions B2015 = Slice.ones (radices P2015.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2016 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2016 : List ℕ := [205553, 144230, 99589, 181674, 58570, 104796, 88467, 198723, 6796, 10001, 164486, 19554, 153001, 51019, 13570, 157789, 201928, 179246, 168630, 47450, 142245, 144241, 125468, 72918, 218673, 183202, 67339, 174480, 50019, 208081, 179242, 4740, 88476, 91372, 103280, 206025]

def B2016 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2016 : coverage (radices P2016.kinds) P2016.rules W2016 ||| exceptions B2016 = Slice.ones (radices P2016.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2017 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2017 : List ℕ := [5260, 47962, 100613, 155049, 16994, 164486, 91892, 10513, 140717, 91891, 219139, 136054, 123909, 117600, 13089, 140685, 72934, 158285, 177154, 197187, 84379, 54931, 10516, 210441, 167062, 188978, 5258, 87988, 148081, 211481, 25674, 19018, 223296, 22676, 201928, 39581, 1809, 202947, 25188]

def B2017 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2017 : coverage (radices P2017.kinds) P2017.rules W2017 ||| exceptions B2017 = Slice.ones (radices P2017.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2018 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2018 : List ℕ := [100613, 91892, 16994, 155049, 5260, 47962, 10513, 164998, 197187, 51547, 140717, 70390, 158285, 177154, 78630, 217601, 124932, 54931, 25674, 87987, 105316, 33965, 210441, 215131, 183698, 60125, 88476, 8993, 15138, 181632, 210969, 175504, 137038, 201408, 169620, 140685, 164534, 1163]

def B2018 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2018 : coverage (radices P2018.kinds) P2018.rules W2018 ||| exceptions B2018 = Slice.ones (radices P2018.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2019 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2019 : List ℕ := [10513, 164998, 91892, 16994, 155049, 47962, 201928, 197187, 51547, 6796, 174480, 99589, 136054, 54931, 81190, 124932, 70374, 156749, 177154, 51539, 217601, 140717, 67867, 164534, 83891, 13089, 214603, 210969, 23697, 188978, 138606, 142221, 55451, 205505, 60061, 17546, 34963, 202944, 15441]

def B2019 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2019 : coverage (radices P2019.kinds) P2019.rules W2019 ||| exceptions B2019 = Slice.ones (radices P2019.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2020 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2020 : List ℕ := [10513, 164998, 91892, 47962, 197187, 155049, 174480, 201928, 115552, 100613, 156749, 188978, 80158, 119852, 168630, 210969, 107821, 16994, 176646, 214603, 33965, 189442, 6796, 124932, 51539, 78630, 217601, 206537, 84379, 211265, 131702, 60650, 18514, 117600, 8929, 140685, 189122, 215107, 86947]

def B2020 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2020 : coverage (radices P2020.kinds) P2020.rules W2020 ||| exceptions B2020 = Slice.ones (radices P2020.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2021 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2021 : List ℕ := [8865, 121156, 99589, 157069, 6228, 46314, 19554, 198155, 172720, 92572, 152433, 209601, 55635, 6796, 17674, 10001, 78558, 157101, 83747, 47450, 90868, 55147, 198723, 138350, 153001, 81126, 83763, 141741, 100901, 121900, 125476, 46298, 53931, 13602]

def B2021 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2021 : coverage (radices P2021.kinds) P2021.rules W2021 ||| exceptions B2021 = Slice.ones (radices P2021.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2022 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2022 : List ℕ := [8865, 99589, 55635, 157069, 46314, 17674, 198723, 78566, 152433, 6228, 92572, 164486, 153001, 202840, 10001, 90868, 43677, 115552, 172720, 138350, 47450, 116008, 6796, 191506, 21153, 198155, 174480, 45794, 59733, 181808, 197315, 173616]

def B2022 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2022 : coverage (radices P2022.kinds) P2022.rules W2022 ||| exceptions B2022 = Slice.ones (radices P2022.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2023 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2023 : List ℕ := [8865, 121156, 99589, 92572, 78566, 6228, 157069, 19554, 46314, 152433, 164486, 198155, 43677, 10001, 55123, 6796, 83763, 182674, 190002, 138350, 211033, 142221, 100901, 189826, 182658, 51027, 120108, 206016, 17674, 60626, 48338, 22164, 34963, 125477, 26708]

def B2023 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2023 : coverage (radices P2023.kinds) P2023.rules W2023 ||| exceptions B2023 = Slice.ones (radices P2023.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2024 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2024 : List ℕ := [8865, 198723, 157069, 46314, 121156, 6228, 17674, 166934, 92572, 152433, 201928, 83763, 174480, 78566, 99589, 154729, 47770, 115552, 90868, 202840, 172672, 6796, 91956, 153001, 138350, 19554, 140145, 43677, 19362, 176838, 117280, 48170, 117864]

def B2024 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2024 : coverage (radices P2024.kinds) P2024.rules W2024 ||| exceptions B2024 = Slice.ones (radices P2024.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 3 runs, 16807 normalized boundary assignments -/
def P2025 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2025 : List ℕ := [198723, 15393, 181104, 132365, 124101, 86708, 51291, 115552, 174480, 164486, 178514, 66214, 58602, 219547, 10001, 218505, 48170]

def B2025 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2025 : coverage (radices P2025.kinds) P2025.rules W2025 ||| exceptions B2025 = Slice.ones (radices P2025.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2026 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2026 : List ℕ := [164486, 124101, 47450, 132365, 22033, 19554, 219523, 90868, 51291, 107757, 168822, 198723, 66214, 176966, 153001, 6796, 34899, 99589, 15394, 207257, 27146, 51539, 140685, 10001, 70310, 86708, 145201, 214408, 55699, 222728, 181058, 1812, 144654, 203096]

def B2026 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2026 : coverage (radices P2026.kinds) P2026.rules W2026 ||| exceptions B2026 = Slice.ones (radices P2026.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2027 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2027 : List ℕ := [164486, 132365, 219523, 19554, 90868, 34899, 107757, 15393, 70326, 47450, 124101, 6796, 115552, 141105, 84379, 176962, 58605, 198723, 22036, 70310, 153001, 168822, 174480, 207257, 136398, 15394, 66230, 99589, 215131, 42221, 22033, 201536, 190546, 103076, 177969]

def B2027 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2027 : coverage (radices P2027.kinds) P2027.rules W2027 ||| exceptions B2027 = Slice.ones (radices P2027.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2028 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2028 : List ℕ := [34899, 124101, 66214, 219523, 144681, 168822, 19554, 132365, 47450, 164486, 23569, 103656, 90868, 215451, 6796, 14882, 88475, 115552, 198723, 22025, 140589, 99589, 176966, 153001, 189682, 10001, 72356, 140017, 26124, 207257, 104812, 5324, 47642, 34093, 86708, 34907, 172752]

def B2028 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2028 : coverage (radices P2028.kinds) P2028.rules W2028 ||| exceptions B2028 = Slice.ones (radices P2028.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2029 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2029 : List ℕ := [198723, 66214, 10001, 124101, 47450, 26124, 176966, 107757, 214408, 153001, 34899, 168822, 90868, 219547, 132365, 115552, 174480, 72348, 14882, 58605, 22036, 145201, 6796, 70326, 99589, 59482, 50019, 181106, 215451, 164534, 70860, 52330, 70310, 140017, 182592]

def B2029 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2029 : coverage (radices P2029.kinds) P2029.rules W2029 ||| exceptions B2029 = Slice.ones (radices P2029.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2030 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2030 : List ℕ := [34899, 176966, 132365, 124101, 86708, 215451, 10001, 6796, 47450, 66214, 153001, 19554, 198723, 70390, 140589, 27146, 174480, 99589, 15393, 214408, 164486, 103264, 60522, 219547, 51291, 182610, 144182, 201928, 123620, 206025, 22033, 109805, 215427, 182592, 103232, 178178, 177014, 203464]

def B2030 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2030 : coverage (radices P2030.kinds) P2030.rules W2030 ||| exceptions B2030 = Slice.ones (radices P2030.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2031 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2031 : List ℕ := [34899, 176966, 201928, 153001, 132365, 66214, 124101, 181106, 51291, 22036, 174480, 70326, 198723, 11473, 99589, 14882, 140589, 164486, 115552, 90868, 219523, 103140, 59482, 215451, 5964, 10001, 170320, 206208, 103108, 21153, 144241, 19362, 206081, 117856]

def B2031 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2031 : coverage (radices P2031.kinds) P2031.rules W2031 ||| exceptions B2031 = Slice.ones (radices P2031.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2032 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2032 : List ℕ := [33933, 67859, 131686, 105308, 21121, 183722, 218675, 26692, 206577, 169134, 52042, 108829, 13570, 71380, 213619, 142753, 179242, 222921, 125469, 88468, 179246, 144230, 25154, 219139, 76708, 185728, 150349, 176646, 221888, 22164, 209921, 88467, 33931]

def B2032 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2032 : coverage (radices P2032.kinds) P2032.rules W2032 ||| exceptions B2032 = Slice.ones (radices P2032.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2033 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2033 : List ℕ := [33933, 67859, 213616, 142753, 105308, 181674, 21121, 179246, 52042, 71380, 108829, 131686, 206577, 13570, 219139, 169128, 142245, 72918, 34443, 25156, 178178, 11553, 111457, 185012, 138606, 111913, 214088, 145734, 43741, 88468, 197219, 150954, 72412, 167078]

def B2033 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2033 : coverage (radices P2033.kinds) P2033.rules W2033 ||| exceptions B2033 = Slice.ones (radices P2033.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2034 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2034 : List ℕ := [67859, 33933, 131686, 142753, 52042, 21636, 218675, 105308, 183722, 71380, 108829, 25154, 179246, 206577, 169134, 21121, 13569, 213619, 125469, 88468, 58570, 144225, 219139, 123909, 176646, 26690, 214088, 54931, 14466, 88339]

def B2034 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2034 : coverage (radices P2034.kinds) P2034.rules W2034 ||| exceptions B2034 = Slice.ones (radices P2034.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2035 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2035 : List ℕ := [67859, 33933, 131686, 105308, 181674, 205553, 142753, 21121, 51019, 26692, 218675, 71380, 108829, 179242, 169134, 123909, 52042, 213616, 219139, 176646, 72918, 15138, 58050, 88468, 144225, 22660, 134246, 125452, 66342, 83891, 183722, 218641, 8993]

def B2035 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2035 : coverage (radices P2035.kinds) P2035.rules W2035 ||| exceptions B2035 = Slice.ones (radices P2035.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 3 runs, 16807 normalized boundary assignments -/
def P2036 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2036 : List ℕ := [8865, 88467, 46314, 104796, 157069, 205552, 13570, 166934, 152433, 6236, 51019, 92572, 183338, 202840, 115976]

def B2036 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2036 : coverage (radices P2036.kinds) P2036.rules W2036 ||| exceptions B2036 = Slice.ones (radices P2036.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2037 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2037 : List ℕ := [21121, 104796, 78566, 181674, 58570, 55635, 92572, 205553, 198155, 144225, 157069, 116008, 13570, 166934, 202840, 121156, 6228, 142245, 218673, 17674, 172720, 35469, 179242, 67347, 8865, 205536, 22612, 125469, 51019, 177538, 70958, 134230, 41637, 152385, 144193]

def B2037 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2037 : coverage (radices P2037.kinds) P2037.rules W2037 ||| exceptions B2037 = Slice.ones (radices P2037.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2038 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2038 : List ℕ := [21121, 58570, 6228, 78566, 152433, 181674, 104792, 157069, 166934, 205553, 55635, 13570, 100901, 92572, 144230, 26692, 17674, 172720, 121172, 202840, 67347, 212001, 35469, 125468, 218675, 142433, 46314, 189834, 119668, 219201, 104796, 109085, 22609, 53891]

def B2038 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2038 : coverage (radices P2038.kinds) P2038.rules W2038 ||| exceptions B2038 = Slice.ones (radices P2038.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2039 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2039 : List ℕ := [8865, 88467, 26692, 46314, 104796, 166934, 152433, 181674, 158605, 209601, 205552, 13570, 198155, 6228, 58573, 93084, 51019, 142433, 55635, 116008, 179242, 43677, 17674, 72918, 100901, 21121, 144230, 220241, 174488, 26380, 116528, 60042, 133205, 203800]

def B2039 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2039 : coverage (radices P2039.kinds) P2039.rules W2039 ||| exceptions B2039 = Slice.ones (radices P2039.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2040 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2040 : List ℕ := [21121, 58570, 144230, 88467, 104796, 17674, 43677, 209601, 166934, 157069, 46314, 125468, 205553, 83763, 6228, 152433, 181674, 134246, 67987, 219203, 70956, 172720, 33997, 140129, 179242, 78566, 100877, 18226, 55635, 216168, 6812, 8881, 100701, 103984]

def B2040 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2040 : coverage (radices P2040.kinds) P2040.rules W2040 ||| exceptions B2040 = Slice.ones (radices P2040.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2041 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2041 : List ℕ := [8865, 88467, 104796, 46314, 157069, 26692, 198155, 152433, 72918, 181674, 43677, 13570, 205553, 93084, 51019, 179242, 6228, 116008, 212193, 131942, 134053, 166934, 172720, 17674, 100877, 142433, 190850, 21572, 71444, 51850, 55123, 205552, 11553, 212001]

def B2041 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2041 : coverage (radices P2041.kinds) P2041.rules W2041 ||| exceptions B2041 = Slice.ones (radices P2041.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2042 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2042 : List ℕ := [8865, 88467, 209601, 104796, 157069, 46314, 17674, 144230, 166934, 26692, 181674, 152433, 205552, 43677, 125468, 55635, 67347, 21121, 100901, 71444, 134246, 92572, 58570, 170064, 78566, 13570, 202832, 116008, 216168, 142433, 170648, 146529]

def B2042 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2042 : coverage (radices P2042.kinds) P2042.rules W2042 ||| exceptions B2042 = Slice.ones (radices P2042.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2043 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(1, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2043 : List ℕ := [34899, 144225, 181674, 26692, 205553, 124101, 132365, 104796, 66214, 67347, 52298, 176966, 218673, 23569, 207256, 179246, 58570, 86708, 142245, 103660, 170320, 21121, 198411, 125468, 27146, 35941, 181104, 141089, 72348, 219523, 99597, 166998, 52106]

def B2043 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2043 : coverage (radices P2043.kinds) P2043.rules W2043 ||| exceptions B2043 = Slice.ones (radices P2043.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2044 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2044 : List ℕ := [205553, 132365, 26692, 88467, 176966, 66214, 34899, 125468, 181674, 144225, 58570, 219523, 104796, 22033, 179246, 86708, 103656, 218675, 59482, 214408, 13570, 144681, 170320, 72918, 35469, 141105, 48170, 123620, 173352, 21897, 8929]

def B2044 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2044 : coverage (radices P2044.kinds) P2044.rules W2044 ||| exceptions B2044 = Slice.ones (radices P2044.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2045 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(3, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2045 : List ℕ := [34899, 144225, 181674, 66214, 124101, 132365, 205553, 26692, 104796, 88467, 58570, 218673, 176966, 125468, 219523, 179246, 13570, 72348, 27146, 164518, 72918, 177450, 51019, 140065, 22036, 125020, 103660, 142245, 50034, 67667, 21121, 101653, 35989]

def B2045 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2045 : coverage (radices P2045.kinds) P2045.rules W2045 ||| exceptions B2045 = Slice.ones (radices P2045.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2046 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 2)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2046 : List ℕ := [205553, 13570, 34899, 144230, 72348, 181674, 125469, 219523, 179246, 27148, 104796, 141105, 58573, 66214, 132365, 178498, 88468, 218675, 21121, 107232, 52330, 125020, 214408, 140001, 59482, 207256, 86708, 144681, 22065, 191114, 86707, 146534, 203288]

def B2046 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2046 : coverage (radices P2046.kinds) P2046.rules W2046 ||| exceptions B2046 = Slice.ones (radices P2046.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2047 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2047 : List ℕ := [121156, 157069, 8865, 46314, 83763, 6228, 100901, 92572, 152433, 78566, 17674, 43677, 198155, 138350, 153457, 166934, 26188, 19210, 209409, 189570, 219139, 170128, 5716, 76059, 77222, 76060, 17546, 222921, 189314, 55123, 123909, 211009, 176642, 214728, 146857, 198219, 125248, 119808, 111876]

def B2047 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2047 : coverage (radices P2047.kinds) P2047.rules W2047 ||| exceptions B2047 = Slice.ones (radices P2047.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2048 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2048 : List ℕ := [209601, 121156, 189826, 43677, 6228, 166934, 17674, 198155, 152177, 92444, 177282, 158605, 81126, 8801, 25740, 55123, 22804, 12898, 50346, 214731, 8865, 100901, 209409, 19210, 138350, 87796, 202840, 43869, 66342, 120836, 189442, 124164, 133965, 170384, 150346, 59546, 218305, 119300, 176770, 81318]

def B2048 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2048 : coverage (radices P2048.kinds) P2048.rules W2048 ||| exceptions B2048 = Slice.ones (radices P2048.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2049 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2049 : List ℕ := [8865, 46314, 55635, 157069, 83763, 6228, 78566, 152433, 42157, 92572, 17674, 198155, 135798, 121092, 101221, 188930, 210945, 125188, 183698, 206537, 105316, 189570, 209473, 71412, 166934, 171158, 217665, 119812, 84251, 214731, 15138, 48490, 198219, 142761, 177282, 8993, 19602, 25740]

def B2049 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2049 : coverage (radices P2049.kinds) P2049.rules W2049 ||| exceptions B2049 = Slice.ones (radices P2049.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2050 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2050 : List ℕ := [8865, 157069, 121156, 46314, 83763, 202840, 166934, 209601, 92572, 17674, 152433, 138350, 189570, 101157, 176646, 5716, 219139, 109413, 125188, 214731, 177282, 181170, 54995, 119812, 17546, 8993, 48362, 43677, 116008, 198155, 6228, 60250, 27212, 198347, 218833, 22673, 105516, 206936]

def B2050 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2050 : coverage (radices P2050.kinds) P2050.rules W2050 ||| exceptions B2050 = Slice.ones (radices P2050.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2051 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2051 : List ℕ := [176966, 34899, 124101, 66214, 141105, 14882, 219523, 132365, 123588, 23953, 72348, 52650, 113508, 167062, 170320, 217601, 5844, 214408, 109349, 25610, 148086, 75507, 124932, 19274, 35091, 198219, 59482, 12833, 177410, 132237, 72540, 109984, 15393, 46378, 150349, 177154, 198217, 111104, 185730, 120836]

def B2051 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2051 : coverage (radices P2051.kinds) P2051.rules W2051 ||| exceptions B2051 = Slice.ones (radices P2051.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2052 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2052 : List ℕ := [176966, 34899, 124101, 72348, 132365, 219523, 27146, 66214, 141105, 26188, 52650, 12833, 178498, 107232, 167062, 25612, 218497, 35093, 123588, 198219, 83891, 132173, 120836, 25610, 101157, 72540, 138606, 50282, 23697, 211201, 120196, 188994, 60122, 6484, 66147, 78694, 34963, 176898, 149323, 17802]

def B2052 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2052 : coverage (radices P2052.kinds) P2052.rules W2052 ||| exceptions B2052 = Slice.ones (radices P2052.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2053 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2053 : List ℕ := [34899, 132365, 66214, 219523, 124101, 176966, 15393, 52330, 72348, 26316, 23953, 15202, 141041, 183698, 101157, 25610, 124932, 198219, 46442, 132237, 107232, 170320, 217601, 207257, 78630, 167062, 86708, 15138, 59610, 156749, 103596, 214603, 43741, 22548, 189442, 141105, 115520, 206024, 118184, 180848]

def B2053 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2053 : coverage (radices P2053.kinds) P2053.rules W2053 ||| exceptions B2053 = Slice.ones (radices P2053.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2054 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2054 : List ℕ := [34899, 124101, 176966, 141105, 66214, 219523, 22036, 214408, 19274, 72540, 132365, 52330, 11681, 107232, 170320, 177154, 26316, 101157, 209409, 70830, 120836, 198219, 178498, 140209, 66150, 34963, 23569, 177474, 167062, 103660, 68259, 138478, 210945, 208289, 34579, 188994, 138606, 133901, 202968, 103784]

def B2054 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2054 : coverage (radices P2054.kinds) P2054.rules W2054 ||| exceptions B2054 = Slice.ones (radices P2054.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2055 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 4)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2055 : List ℕ := [176966, 157069, 8865, 121156, 46314, 132365, 34899, 219523, 27148, 66214, 202840, 17674, 107232, 123588, 138350, 22033, 116008, 43677, 189826, 6228, 83763, 209601, 190786, 144681, 38994, 72348, 14882, 55635, 198155, 148749, 140017]

def B2055 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2055 : coverage (radices P2055.kinds) P2055.rules W2055 ||| exceptions B2055 = Slice.ones (radices P2055.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2056 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 0)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2056 : List ℕ := [209601, 34899, 17674, 121156, 8865, 157069, 219523, 176966, 66214, 27148, 132365, 177346, 52330, 202840, 124101, 74401, 138350, 55635, 125316, 116008, 71772, 198155, 141105, 189826, 14882, 170068, 43677, 6228, 107232, 25804, 22033, 189058]

def B2056 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2056 : coverage (radices P2056.kinds) P2056.rules W2056 ||| exceptions B2056 = Slice.ones (radices P2056.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2057 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(4, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2057 : List ℕ := [8865, 34899, 219523, 124101, 132365, 78566, 6228, 181106, 157069, 17674, 55635, 27148, 172720, 209601, 66214, 121156, 14882, 52330, 144681, 198155, 214408, 189826, 138350, 176966, 103660, 109221, 82611, 59482, 139953]

def B2057 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2057 : coverage (radices P2057.kinds) P2057.rules W2057 ||| exceptions B2057 = Slice.ones (radices P2057.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2058 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(5, 1)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2058 : List ℕ := [8865, 132365, 121156, 189826, 34899, 72348, 209601, 17674, 107232, 152433, 198155, 59485, 176966, 157069, 22036, 172720, 100901, 214408, 78566, 52330, 86708, 27148, 103656, 169814, 83763, 214280, 48170, 55699, 189250, 210305, 209633]

def B2058 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2058 : coverage (radices P2058.kinds) P2058.rules W2058 ||| exceptions B2058 = Slice.ones (radices P2058.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2059 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2059 : List ℕ := [121901, 9489, 79646, 115556, 158837, 201929, 198723, 55979, 174482, 90870, 4748, 18530, 211483, 99589, 190006, 164486, 39595, 47450, 44245, 137038, 153001, 84387, 652, 42205, 111428, 1297, 2130, 148913, 47467, 148302, 26722, 88475, 144238]

def B2059 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2059 : coverage (radices P2059.kinds) P2059.rules W2059 ||| exceptions B2059 = Slice.ones (radices P2059.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2060 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2060 : List ℕ := [134245, 13569, 90830, 211499, 174498, 115532, 88467, 189982, 201937, 121909, 58573, 21124, 67350, 144230, 26690, 84907, 44253, 35467, 137070, 70364, 206065, 211491, 182698, 38101, 215155, 121877, 148909, 1289, 168622, 149366, 2146, 55939, 158789, 125981, 39251, 51570, 168598, 219651, 676]

def B2060 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2060 : coverage (radices P2060.kinds) P2060.rules W2060 ||| exceptions B2060 = Slice.ones (radices P2060.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2061 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2061 : List ℕ := [55635, 91934, 101413, 210113, 17036, 47787, 10338, 156494, 154741, 5393, 157069, 165398, 119620, 78566, 199179, 43354, 148905, 190850, 74484, 149366, 138349, 14434, 43675, 153013, 202843, 21777, 42205, 125957, 70364, 172726, 166290, 89011, 68003, 72603, 197833, 90846, 80291, 18506]

def B2061 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2061 : coverage (radices P2061.kinds) P2061.rules W2061 ||| exceptions B2061 = Slice.ones (radices P2061.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 3 runs, 16807 normalized boundary assignments -/
def P2062 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2062 : List ℕ := [49259, 169814, 77044, 215947, 187442, 207256, 109797, 137897, 75550, 22034, 17228, 107236, 150645, 178498, 10658, 103144]

def B2062 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2062 : coverage (radices P2062.kinds) P2062.rules W2062 ||| exceptions B2062 = Slice.ones (radices P2062.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2063 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2063 : List ℕ := [178498, 215947, 91678, 35925, 86708, 5329, 154677, 156366, 47659, 10658, 17228, 124101, 68259, 54677, 145198, 219523, 59482, 140721, 105709, 80227, 132365, 176966, 170322, 34899, 214409, 67366, 150637, 219651, 39579, 125957, 1289, 182642, 103276, 2130, 210177, 121861]

def B2063 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2063 : coverage (radices P2063.kinds) P2063.rules W2063 ||| exceptions B2063 = Slice.ones (radices P2063.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2064 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2064 : List ℕ := [190006, 115556, 211483, 153005, 174482, 35467, 201929, 26690, 21124, 67350, 13569, 38093, 84899, 47450, 115572, 134245, 88467, 1281, 144230, 90868, 39579, 148877, 44261, 189974, 2114, 47427, 84379, 76187, 13609, 158821, 4772]

def B2064 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2064 : coverage (radices P2064.kinds) P2064.rules W2064 ||| exceptions B2064 = Slice.ones (radices P2064.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2065 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2065 : List ℕ := [5257, 10514, 16996, 47963, 91894, 155053, 99589, 164486, 198723, 44245, 190466, 177686, 84899, 70388, 156278, 54445, 13577, 140681, 51546, 123396, 218113, 137038, 75510, 70372, 51538, 80675, 39771, 148585, 197184, 59093, 1161, 47450, 40085, 35987, 25673]

def B2065 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2065 : coverage (radices P2065.kinds) P2065.rules W2065 ||| exceptions B2065 = Slice.ones (radices P2065.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2066 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2066 : List ℕ := [201929, 174482, 115556, 211483, 153005, 90870, 164486, 34899, 123588, 144681, 86708, 137038, 59482, 109797, 218497, 132365, 182610, 56365, 176966, 206217, 84899, 5321, 47451, 10642, 157238, 17252, 66212, 58605, 197889, 140713, 156877, 103108, 181062]

def B2066 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2066 : coverage (radices P2066.kinds) P2066.rules W2066 ||| exceptions B2066 = Slice.ones (radices P2066.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 3 runs, 16807 normalized boundary assignments -/
def P2067 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2067 : List ℕ := [52043, 142757, 71382, 213616, 168110, 13569, 105308, 222729, 174490, 5289, 13092, 26690, 72916, 186368, 170128]

def B2067 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2067 : coverage (radices P2067.kinds) P2067.rules W2067 ||| exceptions B2067 = Slice.ones (radices P2067.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2068 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2068 : List ℕ := [14594, 52043, 71382, 142757, 21633, 25156, 33933, 67859, 131686, 174490, 211491, 121877, 189966, 148905, 74484, 39258, 122909, 201961, 144230, 183720, 198216, 88467, 206577, 56469, 105304, 17012, 80675, 157262, 148909, 10522, 176174, 115572, 5289, 113957, 206576, 39259, 102748, 74486]

def B2068 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2068 : coverage (radices P2068.kinds) P2068.rules W2068 ||| exceptions B2068 = Slice.ones (radices P2068.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2069 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2069 : List ℕ := [21124, 165398, 58573, 144230, 136617, 43675, 26690, 88467, 115572, 101413, 71446, 13569, 202843, 174490, 8868, 189966, 83766, 210113, 55635, 134245, 116013, 199179, 105517, 17673, 157065, 78564, 120069, 172726, 35467, 59738, 211491, 67350, 149326, 142437, 119668, 6226, 90822, 87830, 25220, 152390, 222401, 1289]

def B2069 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2069 : coverage (radices P2069.kinds) P2069.rules W2069 ||| exceptions B2069 = Slice.ones (radices P2069.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2070 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2070 : List ℕ := [119620, 157069, 165398, 211139, 43162, 82740, 56469, 199179, 136297, 80675, 157262, 75510, 150957, 136553, 101413, 190850, 80611, 215627, 218113, 78566, 17545, 55635, 138349, 189318, 76059, 2322, 120133, 74468, 39250, 39579, 17481, 1289, 170002, 2130, 176646, 35989, 56661, 72091, 92443, 119300]

def B2070 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2070 : coverage (radices P2070.kinds) P2070.rules W2070 ||| exceptions B2070 = Slice.ones (radices P2070.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2071 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2071 : List ℕ := [178498, 82548, 109797, 218497, 188998, 211203, 119941, 132878, 123588, 136361, 215947, 43290, 169814, 35925, 68259, 210947, 119813, 188934, 157390, 132365, 12836, 22546, 25609, 56725, 34899, 176966, 124101, 109989, 219523, 2322, 86708, 39771, 178178, 123396, 1161, 111877, 169686]

def B2071 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2071 : coverage (radices P2071.kinds) P2071.rules W2071 ||| exceptions B2071 = Slice.ones (radices P2071.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2072 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 4), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2072 : List ℕ := [123588, 38995, 132365, 76443, 178498, 218497, 157454, 119620, 165398, 6226, 210113, 190850, 74406, 148749, 40021, 211331, 181110, 17673, 199179, 120005, 66214, 80547, 136489, 150637, 56341, 189062, 211011, 157518, 1289, 149262, 186690, 120197, 112005, 123716]

def B2072 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2072 : coverage (radices P2072.kinds) P2072.rules W2072 ||| exceptions B2072 = Slice.ones (radices P2072.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2073 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2073 : List ℕ := [210462, 121387, 191541, 42193, 136012, 84386, 198723, 164486, 99589, 90868, 3173, 26706, 153001, 84891, 117091, 201422, 177686, 145270, 44269, 2723, 1806, 47450, 84402, 88987, 60653, 185745, 42201, 18514, 90844, 125957, 183219, 112994, 121347, 134253]

def B2073 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2073 : coverage (radices P2073.kinds) P2073.rules W2073 ||| exceptions B2073 = Slice.ones (radices P2073.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2074 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2074 : List ℕ := [134245, 88467, 13569, 33422, 104286, 208117, 112994, 21124, 183211, 221900, 185745, 42201, 84402, 150443, 26690, 67350, 58060, 185012, 2723, 58573, 121395, 144230, 182698, 201438, 66837, 210438, 133219, 44253, 137070, 103276, 186931, 219651, 14126, 177670, 74993, 107801, 145762, 191493, 678, 125981]

def B2074 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2074 : coverage (radices P2074.kinds) P2074.rules W2074 ||| exceptions B2074 = Slice.ones (radices P2074.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 3 runs, 16807 normalized boundary assignments -/
def P2075 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2075 : List ℕ := [210113, 43673, 138348, 83762, 156492, 165269, 100707, 75545, 39596, 55635, 197326, 187444, 190850, 81122, 113185, 55121, 74969]

def B2075 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2075 : coverage (radices P2075.kinds) P2075.rules W2075 ||| exceptions B2075 = Slice.ones (radices P2075.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2076 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (1, 3), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2076 : List ℕ := [209606, 166933, 92570, 152436, 100899, 46313, 189829, 121155, 137070, 2147, 21777, 142453, 78566, 25228, 198158, 44253, 84915, 55635, 17672, 110850, 136044, 202270, 182706, 206041, 51883, 112430, 101413, 75041, 80290, 215115, 165398, 224349, 185745, 119620, 37524, 187059, 117291, 149578, 187267]

def B2076 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2076 : coverage (radices P2076.kinds) P2076.rules W2076 ||| exceptions B2076 = Slice.ones (radices P2076.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2077 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (1, 3), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2077 : List ℕ := [132365, 34899, 123588, 80226, 202590, 654, 68259, 218497, 175349, 100451, 117675, 1301, 145198, 166997, 92250, 215947, 86708, 176966, 109797, 54673, 2147, 35925, 144681, 210438, 178498, 101027, 156364, 131726, 26122, 26125, 13862, 42201, 219523, 197262, 169814, 37596, 66214, 3157, 75, 5968]

def B2077 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2077 : coverage (radices P2077.kinds) P2077.rules W2077 ||| exceptions B2077 = Slice.ones (radices P2077.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2078 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2078 : List ℕ := [198723, 144230, 90868, 121371, 42185, 191533, 84370, 21124, 47450, 173485, 58573, 117083, 26690, 134245, 221940, 164486, 88467, 137038, 99589, 2131, 1293, 210454, 84899, 201462, 44245, 121355, 153001, 678, 191525, 210486, 3157, 112986, 185905, 186913]

def B2078 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2078 : coverage (radices P2078.kinds) P2078.rules W2078 ||| exceptions B2078 = Slice.ones (radices P2078.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 3 runs, 16807 normalized boundary assignments -/
def P2079 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2079 : List ℕ := [54441, 91890, 138060, 100611, 85410, 208926, 42705, 156276, 187412, 78110, 18514, 76697, 222922]

def B2079 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2079 : coverage (radices P2079.kinds) P2079.rules W2079 ||| exceptions B2079 = Slice.ones (radices P2079.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2080 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2080 : List ℕ := [100611, 156276, 202446, 175509, 54441, 80154, 117603, 164486, 197190, 44245, 153001, 47450, 84899, 9481, 125997, 164997, 18514, 78630, 219675, 178178, 2723, 51538, 208921, 185012, 39768, 42217, 175504, 45417, 188468, 123396, 223298, 15137, 25676, 187795, 120835, 189445]

def B2080 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2080 : coverage (radices P2080.kinds) P2080.rules W2080 ||| exceptions B2080 = Slice.ones (radices P2080.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2081 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2081 : List ℕ := [164486, 117667, 44245, 86708, 144681, 202574, 100419, 59482, 166997, 84378, 123588, 132878, 13846, 68259, 178498, 27669, 54697, 19363, 198414, 136052, 107821, 218497, 90868, 27685, 70326, 2699, 215131, 46377, 182675, 168774, 25805, 14674, 5966, 209734, 103140, 211266, 168580]

def B2081 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2081 : coverage (radices P2081.kinds) P2081.rules W2081 ||| exceptions B2081 = Slice.ones (radices P2081.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2082 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1), (3, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2082 : List ℕ := [33933, 71382, 14594, 131686, 117579, 175525, 67859, 209414, 21633, 152500, 202454, 124954, 111913, 52043, 177193, 142757, 21124, 223322, 80130, 217139, 213616, 38614, 156228, 1806, 176646, 123909, 46441, 82354, 3157, 75504, 111462, 2131, 150411, 155740, 141232, 199781, 614, 189445, 33446, 35989, 211494, 146273, 99109, 168092, 165005]

def B2082 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2082 : coverage (radices P2082.kinds) P2082.rules W2082 ||| exceptions B2082 = Slice.ones (radices P2082.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2083 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2083 : List ℕ := [209606, 166933, 152436, 92570, 13569, 100899, 35467, 46313, 88467, 142437, 198158, 26690, 144230, 71446, 124173, 189837, 121171, 21172, 41113, 43673, 135276, 138348, 58573, 119668, 82226, 83762, 59738, 144809, 185012, 157069, 51851, 219219, 217844, 34646, 86724, 182923, 210113, 124165]

def B2083 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2083 : coverage (radices P2083.kinds) P2083.rules W2083 ||| exceptions B2083 = Slice.ones (radices P2083.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2084 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2084 : List ℕ := [209606, 92570, 166933, 121155, 46249, 152180, 189829, 2323, 198158, 150347, 92442, 11429, 169622, 46313, 5718, 152436, 199179, 109861, 167317, 17672, 114987, 92378, 101219, 178178, 2131, 678, 38614, 150952, 123396, 82354, 55443, 123909, 144745, 109408, 147818, 119556, 120835, 614, 219331, 120129, 198350, 177537, 184963, 215627, 214088]

def B2084 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2084 : coverage (radices P2084.kinds) P2084.rules W2084 ||| exceptions B2084 = Slice.ones (radices P2084.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2085 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2085 : List ℕ := [178498, 124101, 68259, 132878, 218497, 35925, 2323, 209414, 152500, 144681, 120835, 614, 169814, 1165, 123588, 92378, 189445, 215947, 46441, 77221, 34963, 92186, 38614, 132237, 181104, 90202, 12838, 221764, 101155, 22547, 34899, 25613, 167061, 109984, 143401, 209734, 11680, 139573, 187795, 46121, 82546, 177409, 132686, 38608, 41177, 86964]

def B2085 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2085 : coverage (radices P2085.kinds) P2085.rules W2085 ||| exceptions B2085 = Slice.ones (radices P2085.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2086 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 0), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2086 : List ℕ := [209606, 189829, 121155, 132878, 35925, 86708, 100899, 169814, 92570, 46313, 152436, 3093, 215947, 59482, 144681, 109797, 1550, 2699, 166933, 5910, 219203, 11365, 132622, 210177, 111873, 152244, 222405, 178498, 86900, 25869, 176774, 210305, 176838]

def B2086 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2086 : coverage (radices P2086.kinds) P2086.rules W2086 ||| exceptions B2086 = Slice.ones (radices P2086.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2087 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2087 : List ℕ := [9489, 158837, 4748, 84387, 79646, 119620, 55979, 165398, 101413, 210113, 199179, 55659, 90868, 137038, 142453, 190850, 78566, 199171, 157069, 44245, 103276, 88499, 59738, 13585, 165382, 70388, 18506, 206025, 145262, 70364, 55635]

def B2087 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2087 : coverage (radices P2087.kinds) P2087.rules W2087 ||| exceptions B2087 = Slice.ones (radices P2087.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2088 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (4, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2088 : List ℕ := [9489, 55979, 158837, 79646, 136014, 84387, 198723, 124101, 68259, 169814, 215947, 47450, 109797, 86708, 132878, 176966, 60525, 4812, 34899, 145206, 153001, 79390, 42197, 158773, 18786, 55851, 84899, 182642, 218505, 47466, 18850, 140681, 51546]

def B2088 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2088 : coverage (radices P2088.kinds) P2088.rules W2088 ||| exceptions B2088 = Slice.ones (radices P2088.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2089 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2089 : List ℕ := [13569, 101413, 55635, 157069, 84907, 103260, 165398, 78566, 142453, 26690, 210153, 199179, 168622, 71454, 125981, 21777, 206065, 35467, 144230, 190850, 215155, 21124, 18538, 219699, 88979, 25228, 58573, 198755, 47466, 107805, 137046, 210113, 178594, 88963, 168606, 55955, 49866, 49867, 70356, 9505, 210145]

def B2089 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2089 : coverage (radices P2089.kinds) P2089.rules W2089 ||| exceptions B2089 = Slice.ones (radices P2089.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2090 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(1, 3), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2090 : List ℕ := [34899, 144230, 169838, 86708, 13569, 109797, 215947, 103132, 144681, 35917, 219523, 68259, 125981, 178498, 67350, 215155, 21124, 168814, 206041, 35467, 134245, 206257, 66198, 88595, 34915, 124101, 177710, 44253, 51306, 21905, 109813, 18506, 71518, 215979]

def B2090 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2090 : coverage (radices P2090.kinds) P2090.rules W2090 ||| exceptions B2090 = Slice.ones (radices P2090.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2091 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2091 : List ℕ := [13569, 199179, 153001, 84899, 90868, 119620, 134245, 44245, 190874, 137038, 67350, 47450, 210153, 55947, 101413, 26690, 107821, 169494, 51851, 215131, 78582, 144230, 55643, 157101, 42189, 119668, 88467, 71446, 4772, 142437, 164486, 13577, 168630, 136038, 84371, 58573, 21124, 125989, 14418]

def B2091 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2091 : coverage (radices P2091.kinds) P2091.rules W2091 ||| exceptions B2091 = Slice.ones (radices P2091.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2092 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (5, 1), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2092 : List ℕ := [13569, 215947, 90868, 134245, 109781, 47450, 153001, 169814, 21124, 35467, 215971, 26690, 67350, 109797, 169806, 88731, 206249, 125997, 168630, 145206, 215131, 99597, 103156, 176998, 59482, 198739, 68259, 34883, 177014, 158757, 132886, 219675, 9449, 178498, 18514]

def B2092 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2092 : coverage (radices P2092.kinds) P2092.rules W2092 ||| exceptions B2092 = Slice.ones (radices P2092.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2093 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2093 : List ℕ := [47450, 190850, 44245, 4708, 99333, 84771, 90868, 135798, 152937, 9353, 164486, 210113, 55635, 153001, 84251, 165398, 42157, 157069, 198723, 78566, 119620, 199179, 176646, 47322, 99589, 84899, 55963, 91060, 158829, 33965, 14610, 21092, 142765, 26706]

def B2093 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2093 : coverage (radices P2093.kinds) P2093.rules W2093 ||| exceptions B2093 = Slice.ones (radices P2093.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2094 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2094 : List ℕ := [144681, 84899, 35925, 137038, 99461, 90868, 219523, 47450, 25188, 109797, 152745, 136910, 168822, 132878, 209921, 198723, 215947, 177686, 26642, 142765, 218241, 47386, 68259, 21028, 169686, 123588, 84827, 206217, 152617, 178498, 182674, 21897, 169846, 9481, 84059, 210241, 9417, 206209, 51546]

def B2094 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2094 : coverage (radices P2094.kinds) P2094.rules W2094 ||| exceptions B2094 = Slice.ones (radices P2094.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2095 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(4, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2095 : List ℕ := [144681, 84899, 199179, 119620, 90804, 44245, 169814, 190850, 101413, 47194, 84643, 210113, 136974, 153001, 59482, 86708, 215131, 78502, 18514, 99525, 137038, 190866, 107821, 164678, 55963, 177718, 206217, 219659, 55635, 168630, 107757, 164486, 215451, 202840, 49450, 10001, 115552]

def B2095 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2095 : coverage (radices P2095.kinds) P2095.rules W2095 ||| exceptions B2095 = Slice.ones (radices P2095.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2096 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2096 : List ℕ := [21633, 52043, 71382, 142757, 14594, 101413, 165398, 157069, 119668, 25156, 210153, 55635, 88467, 143974, 58509, 78566, 190874, 88339, 215627, 122908, 105304, 206576, 183722, 206577, 183720, 144230, 84747, 71446, 215563, 44261, 51851, 105308, 124165, 136790, 59586, 170000, 144705, 177326]

def B2096 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2096 : coverage (radices P2096.kinds) P2096.rules W2096 ||| exceptions B2096 = Slice.ones (radices P2096.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2097 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (3, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2097 : List ℕ := [67859, 33933, 131686, 178498, 218497, 109797, 25156, 144681, 71382, 52043, 142757, 14338, 86708, 169814, 215947, 59482, 13313, 119300, 14594, 209961, 164518, 190490, 21889, 199307, 199243, 109989, 34963, 132878, 142565, 219155, 68235, 34061, 68363]

def B2097 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2097 : coverage (radices P2097.kinds) P2097.rules W2097 ||| exceptions B2097 = Slice.ones (radices P2097.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 1 marks, 3 runs, 235298 normalized boundary assignments -/
def P2098 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([(0, 3)] : List (ℕ × ℕ)) then .mark else if e ∈ ([(5, 1), (4, 2), (5, 2)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2098 : List ℕ := [210113, 34899, 169814, 157069, 21124, 101413, 67350, 59482, 215947, 21316, 144681, 78566, 58573, 134181, 86708, 27010, 199179, 109797, 51851, 88403, 210153, 178498, 142437, 67094, 124165, 21761, 26690, 219475, 119540, 144038, 142565, 84619, 199307, 124173, 171112, 168046, 210305, 59714]

def B2098 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2098 : coverage (radices P2098.kinds) P2098.rules W2098 ||| exceptions B2098 = Slice.ones (radices P2098.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2099 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3), (4, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2099 : List ℕ := [18532, 4745, 42194, 121389, 191542, 210459, 198720, 121388, 99589, 210457, 191538, 115552, 201928, 164486, 174480, 175026, 116588, 203993, 144206, 88499, 58581, 47467, 21137, 18530, 83380, 70364, 1289, 90854, 134254, 13586, 75547, 205505, 6796, 153005, 60634, 90870, 150641, 2132, 148877, 39594, 67379, 113189, 181634, 137577, 179222, 211480, 76196, 2724, 148909, 184960, 164502, 198747, 79667, 42202, 112128, 121856]

def B2099 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2099 : coverage (radices P2099.kinds) P2099.rules W2099 ||| exceptions B2099 = Slice.ones (radices P2099.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

/-- K33_1: 0 marks, 4 runs, 823543 normalized boundary assignments -/
def P2100 : Stencil := ⟨[], [(0, 3), (0, 4), (5, 0), (1, 3), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2)],
  fun e => if e ∈ ([] : List (ℕ × ℕ)) then .mark else if e ∈ ([(0, 3), (0, 4), (1, 3), (5, 1)] : List (ℕ × ℕ)) then .run else .direct⟩

def W2100 : List ℕ := [178730, 87444, 141733, 49995, 124444, 21121, 208113, 58570, 72918, 198752, 181672, 144230, 218675, 104796, 13570, 136041, 44250, 18508, 125469, 47467, 66838, 164488, 84916, 26690, 153013, 4753, 90846, 2145, 35469, 88467, 117100, 137049, 210435, 6828, 145761, 187446, 205552, 121349, 183210, 46955, 58573, 201937, 166560, 104280, 215155, 174498, 75571, 220161, 3154, 44274, 120340, 189966, 113152, 44261, 191488]

def B2100 : List ℕ := []

set_option maxRecDepth 100000 in
theorem T2100 : coverage (radices P2100.kinds) P2100.rules W2100 ||| exceptions B2100 = Slice.ones (radices P2100.kinds) := by
  rw [← coverageCached_eq]
  decide +kernel

end Seven.GateG1
