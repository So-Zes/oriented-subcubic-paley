module

public import Draft.Core.PentLimbDense0
public import Draft.Core.PentLimbDense1
public import Draft.Core.PentLimbDense2
public import Draft.Core.PentLimbDense3
public import Draft.Core.PentLimbDense4
public import Draft.Core.PentLimbDense5
public import Draft.Core.PentLimbDense6
public import Draft.Core.PentLimbDense7

@[expose] public section

/-! Index the boundary rows by the seven orientation bits. -/

namespace Seven.ThreeLimb

def denseAt (s : Fin 128) : Array Nat := #[
  dense0,dense1,dense2,dense3,dense4,dense5,dense6,dense7,
  dense8,dense9,dense10,dense11,dense12,dense13,dense14,dense15,
  dense16,dense17,dense18,dense19,dense20,dense21,dense22,dense23,
  dense24,dense25,dense26,dense27,dense28,dense29,dense30,dense31,
  dense32,dense33,dense34,dense35,dense36,dense37,dense38,dense39,
  dense40,dense41,dense42,dense43,dense44,dense45,dense46,dense47,
  dense48,dense49,dense50,dense51,dense52,dense53,dense54,dense55,
  dense56,dense57,dense58,dense59,dense60,dense61,dense62,dense63,
  dense64,dense65,dense66,dense67,dense68,dense69,dense70,dense71,
  dense72,dense73,dense74,dense75,dense76,dense77,dense78,dense79,
  dense80,dense81,dense82,dense83,dense84,dense85,dense86,dense87,
  dense88,dense89,dense90,dense91,dense92,dense93,dense94,dense95,
  dense96,dense97,dense98,dense99,dense100,dense101,dense102,dense103,
  dense104,dense105,dense106,dense107,dense108,dense109,dense110,dense111,
  dense112,dense113,dense114,dense115,dense116,dense117,dense118,dense119,
  dense120,dense121,dense122,dense123,dense124,dense125,dense126,dense127][s.val]?.getD #[]

end Seven.ThreeLimb
