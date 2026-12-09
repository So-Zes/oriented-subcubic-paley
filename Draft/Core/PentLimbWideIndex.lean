module

public import Draft.Core.PentLimbWide0
public import Draft.Core.PentLimbWide1
public import Draft.Core.PentLimbWide2
public import Draft.Core.PentLimbWide3
public import Draft.Core.PentLimbWide4
public import Draft.Core.PentLimbWide5
public import Draft.Core.PentLimbWide6
public import Draft.Core.PentLimbWide7
public import Draft.Core.PentLimbWide8
public import Draft.Core.PentLimbWide9
public import Draft.Core.PentLimbWide10
public import Draft.Core.PentLimbWide11
public import Draft.Core.PentLimbWide12
public import Draft.Core.PentLimbWide13
public import Draft.Core.PentLimbWide14
public import Draft.Core.PentLimbWide15
public import Draft.Core.PentLimbWide16
public import Draft.Core.PentLimbWide17
public import Draft.Core.PentLimbWide18
public import Draft.Core.PentLimbWide19
public import Draft.Core.PentLimbWide20
public import Draft.Core.PentLimbWide21
public import Draft.Core.PentLimbWide22
public import Draft.Core.PentLimbWide23
public import Draft.Core.PentLimbWide24
public import Draft.Core.PentLimbWide25
public import Draft.Core.PentLimbWide26
public import Draft.Core.PentLimbWide27
public import Draft.Core.PentLimbWide28
public import Draft.Core.PentLimbWide29
public import Draft.Core.PentLimbWide30
public import Draft.Core.PentLimbWide31

@[expose] public section

/-! Index the boundary rows by the seven orientation bits. -/

namespace Seven.ThreeLimb

def wideAt (s : Fin 128) : Array Nat := #[
  wide0,wide1,wide2,wide3,wide4,wide5,wide6,wide7,
  wide8,wide9,wide10,wide11,wide12,wide13,wide14,wide15,
  wide16,wide17,wide18,wide19,wide20,wide21,wide22,wide23,
  wide24,wide25,wide26,wide27,wide28,wide29,wide30,wide31,
  wide32,wide33,wide34,wide35,wide36,wide37,wide38,wide39,
  wide40,wide41,wide42,wide43,wide44,wide45,wide46,wide47,
  wide48,wide49,wide50,wide51,wide52,wide53,wide54,wide55,
  wide56,wide57,wide58,wide59,wide60,wide61,wide62,wide63,
  wide64,wide65,wide66,wide67,wide68,wide69,wide70,wide71,
  wide72,wide73,wide74,wide75,wide76,wide77,wide78,wide79,
  wide80,wide81,wide82,wide83,wide84,wide85,wide86,wide87,
  wide88,wide89,wide90,wide91,wide92,wide93,wide94,wide95,
  wide96,wide97,wide98,wide99,wide100,wide101,wide102,wide103,
  wide104,wide105,wide106,wide107,wide108,wide109,wide110,wide111,
  wide112,wide113,wide114,wide115,wide116,wide117,wide118,wide119,
  wide120,wide121,wide122,wide123,wide124,wide125,wide126,wide127][s.val]?.getD #[]

end Seven.ThreeLimb
