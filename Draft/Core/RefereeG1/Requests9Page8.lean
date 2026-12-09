module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_93

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page8

open GateSheet GateBits

def codes : List Nat := [5123, 10955, 13169, 13223, 13871, 15329, 221, 227, 2405, 6779, 545, 551, 2729, 7103, 4433, 4439, 4511, 4673, 13181, 13187, 13259, 13421, 653, 659, 2837, 7211, 1625, 1631, 3809, 8183, 4565, 4781, 5267, 11099, 13286, 13289, 13295, 13313, 13529, 14015]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 5123) P1991 W1991 B1991
      (by decide +kernel) (by decide +kernel) rfl T1991),
    Or.inl (PublishedFull.of_table (stencil models[9]! 10955) P1992 W1992 B1992
      (by decide +kernel) (by decide +kernel) rfl T1992),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13169) P1993 W1993 B1993
      (by decide +kernel) (by decide +kernel) rfl T1993),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13223) P1994 W1994 B1994
      (by decide +kernel) (by decide +kernel) rfl T1994),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13871) P1995 W1995 B1995
      (by decide +kernel) (by decide +kernel) rfl T1995),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15329) P1996 W1996 B1996
      (by decide +kernel) (by decide +kernel) rfl T1996),
    Or.inl (PublishedFull.of_table (stencil models[9]! 221) P1997 W1997 B1997
      (by decide +kernel) (by decide +kernel) rfl T1997),
    Or.inl (PublishedFull.of_table (stencil models[9]! 227) P1998 W1998 B1998
      (by decide +kernel) (by decide +kernel) rfl T1998),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2405) P1999 W1999 B1999
      (by decide +kernel) (by decide +kernel) rfl T1999),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6779) P2000 W2000 B2000
      (by decide +kernel) (by decide +kernel) rfl T2000),
    Or.inl (PublishedFull.of_table (stencil models[9]! 545) P2001 W2001 B2001
      (by decide +kernel) (by decide +kernel) rfl T2001),
    Or.inl (PublishedFull.of_table (stencil models[9]! 551) P2002 W2002 B2002
      (by decide +kernel) (by decide +kernel) rfl T2002),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2729) P2003 W2003 B2003
      (by decide +kernel) (by decide +kernel) rfl T2003),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7103) P2004 W2004 B2004
      (by decide +kernel) (by decide +kernel) rfl T2004),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4433) P2005 W2005 B2005
      (by decide +kernel) (by decide +kernel) rfl T2005),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4439) P2006 W2006 B2006
      (by decide +kernel) (by decide +kernel) rfl T2006),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4511) P2007 W2007 B2007
      (by decide +kernel) (by decide +kernel) rfl T2007),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4673) P2008 W2008 B2008
      (by decide +kernel) (by decide +kernel) rfl T2008),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13181) P2009 W2009 B2009
      (by decide +kernel) (by decide +kernel) rfl T2009),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13187) P2010 W2010 B2010
      (by decide +kernel) (by decide +kernel) rfl T2010),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13259) P2011 W2011 B2011
      (by decide +kernel) (by decide +kernel) rfl T2011),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13421) P2012 W2012 B2012
      (by decide +kernel) (by decide +kernel) rfl T2012),
    Or.inl (PublishedFull.of_table (stencil models[9]! 653) P2013 W2013 B2013
      (by decide +kernel) (by decide +kernel) rfl T2013),
    Or.inl (PublishedFull.of_table (stencil models[9]! 659) P2014 W2014 B2014
      (by decide +kernel) (by decide +kernel) rfl T2014),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2837) P2015 W2015 B2015
      (by decide +kernel) (by decide +kernel) rfl T2015),
    Or.inl (PublishedFull.of_table (stencil models[9]! 7211) P2016 W2016 B2016
      (by decide +kernel) (by decide +kernel) rfl T2016),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1625) P2017 W2017 B2017
      (by decide +kernel) (by decide +kernel) rfl T2017),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1631) P2018 W2018 B2018
      (by decide +kernel) (by decide +kernel) rfl T2018),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3809) P2019 W2019 B2019
      (by decide +kernel) (by decide +kernel) rfl T2019),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8183) P2020 W2020 B2020
      (by decide +kernel) (by decide +kernel) rfl T2020),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4565) P2021 W2021 B2021
      (by decide +kernel) (by decide +kernel) rfl T2021),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4781) P2022 W2022 B2022
      (by decide +kernel) (by decide +kernel) rfl T2022),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5267) P2023 W2023 B2023
      (by decide +kernel) (by decide +kernel) rfl T2023),
    Or.inl (PublishedFull.of_table (stencil models[9]! 11099) P2024 W2024 B2024
      (by decide +kernel) (by decide +kernel) rfl T2024),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13286) P2025 W2025 B2025
      (by decide +kernel) (by decide +kernel) rfl T2025),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13289) P2026 W2026 B2026
      (by decide +kernel) (by decide +kernel) rfl T2026),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13295) P2027 W2027 B2027
      (by decide +kernel) (by decide +kernel) rfl T2027),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13313) P2028 W2028 B2028
      (by decide +kernel) (by decide +kernel) rfl T2028),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13529) P2029 W2029 B2029
      (by decide +kernel) (by decide +kernel) rfl T2029),
    Or.inl (PublishedFull.of_table (stencil models[9]! 14015) P2030 W2030 B2030
      (by decide +kernel) (by decide +kernel) rfl T2030),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page8
