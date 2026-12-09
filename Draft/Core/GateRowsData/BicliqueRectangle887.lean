module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F887

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x4d0e351440c027, 0x5923ea23091016, 0x4687580531be2c, 0x805c4538db4cdc2c,
   0x810e2d5aa9b4a616, 0x808766e5713daa27, 0x809850f27221be2c, 0x582ab35b7cc027,
   0x40b4450181aa27, 0x63c6350181aa27, 0x80d374f6b1811016, 0x556358a37cdc2c]

def area0 : Nat := 0x20181148a4821216518869006082c818106705a81318548022008000824820012518869006082c81800070580000000000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x81468d535d54a616, 0x407009ca20a616, 0x55ac69ca20a616, 0x4c26357181aa27,
   0x514c6aaa20a616, 0x559026a1811016, 0x8d40a34a3a71aa27, 0x8c806687fce0a616,
   0x8d07668a23091016, 0x86d563588175aa27, 0x89aac6361224a616, 0xc3c72a0a93091016]

def area1 : Nat := 0x200050420004110652511e45c514964401000011152088500200010400000000650080c004514000010100010018004100

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x47a299aa1dba60, 0x5414f6b1811016, 0x63a3ea23091016, 0x80956536b46cdc2c,
   0x806ac6e272b9aa27, 0x80dc8379d46cdc2c, 0x814e4c74ed54a616, 0x81872678b2b9aa27,
   0x416db30508de16, 0x513461f3091016, 0x4baa371c40c027, 0x552fd3ad31be2c]

def area2 : Nat := 0x904f117da15415d84c080d004000000240100010108000116c4255097016401c82e519fc25c859646008ca0c0000003189

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8046912a929dc627, 0x804d09c8e51c7c16, 0x804291935981aa27, 0x80478d64e5551016,
   0x42a8a6fa84a027, 0x454dc30508de16, 0x50e2d53508de16, 0x4a22c53508de16,
   0x58ca09c1351016, 0x4c7144e348c027, 0x47cd6731811016, 0x814ea645f4e22034]

def area3 : Nat := 0x4a014035890402000c404000000158102000801600080410047002020280040080d040420000000041000840208096

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x86c74aca5c498468, 0x81140d3aa4314e34, 0x4795250a20a616, 0x5b6a97e181aa27,
   0x404608e1c1be2c, 0x4088854b80c027, 0x402dfa90e11016, 0x8c984c98db4cdc2c,
   0x43e5b5713daa27, 0x41a85aa9b4a616, 0x80234db4c4d0de16, 0x426d98db4cdc2c]

def area4 : Nat := 0x8020020104080001002080800000000086001022080000000a209184008069005c084800000000002070000044840a1060

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x538a61f5091016, 0x6250271a84c027, 0x48c63a2c094c2c, 0x8e828e48f34cdc2c,
   0x4e2536b46cdc2c, 0x8c81472a99b4a616, 0x8d442395693daa27, 0x5c46e272b9aa27,
   0x4c6ae6ba84a027, 0x45aa828508de16, 0x90e329d699d0464f, 0x46b1b37bf1ae2c]

def area5 : Nat := 0x8005001f904000d8258205007cc14080000da2400000000081012094268300206c01b0c240920800000204800940010094

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x805be989d0e11016, 0x8d54403374e02a4f, 0x632dd37a98464f, 0x80404c227225be2c,
   0x808074c35b68c027, 0x81878746a891824f, 0x809ab0f019c5824f, 0x804c8bb0d9d2944f,
   0x40b0f35ce0a616, 0x52a8971ce07c16, 0x5ec5d3aa71c627, 0x54300aaa20a616]

def area6 : Nat := 0x180040a5a266912001e8c1a41080d2000000800400020000000000420006080e3034010003080d0040000000000000708

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x4e25f87a8dc627, 0x4654439c40c027, 0x5c486605187c16, 0x49d00733091016,
   0x8090c728e5547c16, 0x584c88db4cdc2c, 0x500702e2b9aa27, 0x476e043d54a616,
   0x476748c554de16, 0x45afc6a1811016, 0x5b65c022990a4f, 0x4c7316aab8464f]

def area7 : Nat := 0x40004400900628178386101a000000002481103421d104480208150424824c80f939b500a0b20000118800020001180584

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0x5c66b39b7cc027, 0x4e0068c9414c2c, 0x46a9c88b7cc027, 0x5203c315160416,
   0x4c7384d1811016, 0x4b8a61f5091016, 0x5bb0271a84c027, 0x448d661528d04f,
   0x4367187d514e34, 0x5a29c9c220a616, 0x8f072069c369104f, 0x479428f34cdc2c]

def area8 : Nat := 0x2000000800ca508820098204320a006185842000000000801058016002242584b0802d04402000001041060822104001e

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x46acd9a1b4a616, 0x462a1a99b4a616, 0x4e2fc5693daa27, 0x86c40a2aa220a616,
   0x85c210055181aa27, 0x6986469c40c027, 0x55a3236d31be2c, 0x4c2d46f9c0a027,
   0x80156639c2b8464f, 0x802a6c6895542a6d, 0x8023a354e46c54d3, 0x47d1c27221be2c]

def area9 : Nat := 0x8018410800421000000000000000000000000000000016e026882406d80a60af80fe80000b6029a0a402d00240a688840

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x41112a637cdc2c, 0x4114f699921c60, 0x428c086326946d, 0x4150fa51a1824f,
   0x46235444494c2c, 0x5b918aa9b4a616, 0x6749aaa9351016, 0x53b1157348c027,
   0x47235a29bd4c2c, 0x6889b732221c60, 0x45ecc032b2984f, 0x4cedf2da71aa27]

def area10 : Nat := 0x8404308200000020000801004000000010800000000002001080180200027040e10986d908000000000000001004900000

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

def hubs11 : List Nat :=
  [0x58e6042ce0a616]

def area11 : Nat := 0x4010000000000000000000000000

theorem checked11 : Covered area11 :=
  Masks.Cover.packed hubs11 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| (area9 ||| (area10 ||| area11)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join (checked9.join (checked10.join checked11))))

end Seven.GateStar.Joint.F887

namespace Seven.GateStar.Bank

theorem r004011142 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs004N.fits Hubs011F.fits Hubs142F.fits Hubs004N.sound Hubs011F.sound Hubs142F.sound Joint.F887.complete.read

end Seven.GateStar.Bank
