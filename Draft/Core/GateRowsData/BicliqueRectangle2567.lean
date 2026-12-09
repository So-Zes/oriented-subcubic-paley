module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2567

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs543F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2fd521445010, 0x34680b506008, 0x34e8ab0d4864, 0x348519a84018,
   0x2d8661e89c28, 0x2e96f224c84e, 0x3367a321368a, 0x346519746c15,
   0x336619389228, 0x33686bd58632, 0x3367a3753a5c, 0x30152938822a]

def area0 : Nat := 0x9efe19c8e7049896f600b020e0cac36fdff73ef0cbe7f809b04aa1adc7fc4bc92fe12b16767ae46ba4ab53bc5a6579e08b12ad0e410848aa92adcef026a0ca0433ddf516545555b4d3f16f45b92c787df2558de237fe7bf967279e12625bf923c083872b1dbd36d5d7c73f0de461ddaf94b7d6f76ffcbfd63ddbf9eb91ae92ad4ef16995e7822cd2b579152f24ae52d57bd92f832810cf77d459515556d34fc53d14e4b1e1d749563588d7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2d6451406c30, 0x34e6431d4808, 0x33a844053a80, 0x2dc51a24a228,
   0x34862309426a, 0x2db521646430, 0x3368aa2c6428, 0x3156e3091461,
   0x34852238ce32, 0x1a7be9ac15, 0x31675b594830, 0x34b7fb597c24]

def area1 : Nat := 0x87fe1b797f41fd96fc10016d452696ff5ff54a550d87d4104928e4a184a140942041a242264230490530141252b908810416d65bd96c4db1b6d61ad969608202485b5924a08306085b5120c088500748b500400140061ff8ffe16d07f636d040018551064bbd7fc00914721f51046423908412800000000480000948c100040050094ae42204004b194fe4b136c698186be52155440105164410534400204003ee5b6c5310b286105c6c7ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2fd7a351142a, 0x2a4321386c28, 0x32280bd19080, 0x3156e249145c,
   0x2d64e9646008, 0x34ba1b118082, 0x348868dc6410, 0x31652a350e2d,
   0x33e87348d661, 0x347872f8d62e, 0x349a1b597a9f, 0x34e8ab513a17]

def area2 : Nat := 0x96ba16cb7f800085304b092e0092000000030c20080000090800a12f400750fd47708bc0257ef1398487d0250010ca840182688a28248c3232cacb302835619fe64e316e01b88eeb4495fbc6ea129d6cb001030a1fbe59d857251c000210c00020081c6020814885289c205300862002843d001d43f51dc22f009335c4110043cdf710ccdb220e48600004021008402900c080335c6d103000801b6c2802b7c8da0000d78000029a12688c2

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a433d0e32, 0x2f779330a42a, 0x3168430d0e4e, 0x30f7b319808b,
   0x34e67a90f44e, 0x3177d3314623, 0x34b8729c9c17, 0x2dc6c214ba4e,
   0x33686b0cca32, 0x34867315489e, 0x33680b20aa32, 0x2d7651acc218]

def area3 : Nat := 0x2109df416d18d200008022008842b02e40980338dcf170c0216f01a476fdc97727d1a666fc400000000000218467159846800000092260080002001902400000000000000000000000090075bd1003dbf12f240136ac487421d004142d254594d6d3000000000000000000002020818802019af601d88f461992fb29d0015f5c4144112c23124841500024830005655b08fe73800e50b000250b14245080422421d4b4da674bec23308adab

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x3483d190be28, 0x3017a3210c18, 0x34899c593a40]

def area4 : Nat := 0x20000000000008220000259002425900000000000000026449902406d809444910004040218c2500104000218c00002000000240080100008102048620104823010400000000000200490000009000000000000000008000000000002088000096400909640000000000000000900240000960251000000001008630940041000086300000000000000000000000000002188041208c04100000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨5,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨5,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2567

namespace Seven.GateStar.Bank

theorem r034543141 : AllLabels ⟨0,3,4⟩ ⟨5,4,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs543F.fits Hubs141F.fits Hubs034N.sound Hubs543F.sound Hubs141F.sound true 1 Joint.F2567.selected Joint.F2567.complete

end Seven.GateStar.Bank
