module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_93

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests9Page7

open GateSheet GateBits

def codes : List Nat := [2249, 6623, 197, 413, 899, 6731, 521, 575, 1223, 2681, 1547, 1709, 3653, 8027, 4409, 4625, 5111, 10943, 13157, 13211, 13859, 15317, 155, 317, 2261, 6635, 209, 425, 911, 6743, 533, 587, 1235, 2693, 1559, 1721, 3665, 8039, 4421, 4637]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[9]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[9]! 2249) P1951 W1951 B1951
      (by decide +kernel) (by decide +kernel) rfl T1951),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6623) P1952 W1952 B1952
      (by decide +kernel) (by decide +kernel) rfl T1952),
    Or.inl (PublishedFull.of_table (stencil models[9]! 197) P1953 W1953 B1953
      (by decide +kernel) (by decide +kernel) rfl T1953),
    Or.inl (PublishedFull.of_table (stencil models[9]! 413) P1954 W1954 B1954
      (by decide +kernel) (by decide +kernel) rfl T1954),
    Or.inl (PublishedFull.of_table (stencil models[9]! 899) P1955 W1955 B1955
      (by decide +kernel) (by decide +kernel) rfl T1955),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6731) P1956 W1956 B1956
      (by decide +kernel) (by decide +kernel) rfl T1956),
    Or.inl (PublishedFull.of_table (stencil models[9]! 521) P1957 W1957 B1957
      (by decide +kernel) (by decide +kernel) rfl T1957),
    Or.inl (PublishedFull.of_table (stencil models[9]! 575) P1958 W1958 B1958
      (by decide +kernel) (by decide +kernel) rfl T1958),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1223) P1959 W1959 B1959
      (by decide +kernel) (by decide +kernel) rfl T1959),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2681) P1960 W1960 B1960
      (by decide +kernel) (by decide +kernel) rfl T1960),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1547) P1961 W1961 B1961
      (by decide +kernel) (by decide +kernel) rfl T1961),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1709) P1962 W1962 B1962
      (by decide +kernel) (by decide +kernel) rfl T1962),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3653) P1963 W1963 B1963
      (by decide +kernel) (by decide +kernel) rfl T1963),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8027) P1964 W1964 B1964
      (by decide +kernel) (by decide +kernel) rfl T1964),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4409) P1965 W1965 B1965
      (by decide +kernel) (by decide +kernel) rfl T1965),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4625) P1966 W1966 B1966
      (by decide +kernel) (by decide +kernel) rfl T1966),
    Or.inl (PublishedFull.of_table (stencil models[9]! 5111) P1967 W1967 B1967
      (by decide +kernel) (by decide +kernel) rfl T1967),
    Or.inl (PublishedFull.of_table (stencil models[9]! 10943) P1968 W1968 B1968
      (by decide +kernel) (by decide +kernel) rfl T1968),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13157) P1969 W1969 B1969
      (by decide +kernel) (by decide +kernel) rfl T1969),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13211) P1970 W1970 B1970
      (by decide +kernel) (by decide +kernel) rfl T1970),
    Or.inl (PublishedFull.of_table (stencil models[9]! 13859) P1971 W1971 B1971
      (by decide +kernel) (by decide +kernel) rfl T1971),
    Or.inl (PublishedFull.of_table (stencil models[9]! 15317) P1972 W1972 B1972
      (by decide +kernel) (by decide +kernel) rfl T1972),
    Or.inl (PublishedFull.of_table (stencil models[9]! 155) P1973 W1973 B1973
      (by decide +kernel) (by decide +kernel) rfl T1973),
    Or.inl (PublishedFull.of_table (stencil models[9]! 317) P1974 W1974 B1974
      (by decide +kernel) (by decide +kernel) rfl T1974),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2261) P1975 W1975 B1975
      (by decide +kernel) (by decide +kernel) rfl T1975),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6635) P1976 W1976 B1976
      (by decide +kernel) (by decide +kernel) rfl T1976),
    Or.inl (PublishedFull.of_table (stencil models[9]! 209) P1977 W1977 B1977
      (by decide +kernel) (by decide +kernel) rfl T1977),
    Or.inl (PublishedFull.of_table (stencil models[9]! 425) P1978 W1978 B1978
      (by decide +kernel) (by decide +kernel) rfl T1978),
    Or.inl (PublishedFull.of_table (stencil models[9]! 911) P1979 W1979 B1979
      (by decide +kernel) (by decide +kernel) rfl T1979),
    Or.inl (PublishedFull.of_table (stencil models[9]! 6743) P1980 W1980 B1980
      (by decide +kernel) (by decide +kernel) rfl T1980),
    Or.inl (PublishedFull.of_table (stencil models[9]! 533) P1981 W1981 B1981
      (by decide +kernel) (by decide +kernel) rfl T1981),
    Or.inl (PublishedFull.of_table (stencil models[9]! 587) P1982 W1982 B1982
      (by decide +kernel) (by decide +kernel) rfl T1982),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1235) P1983 W1983 B1983
      (by decide +kernel) (by decide +kernel) rfl T1983),
    Or.inl (PublishedFull.of_table (stencil models[9]! 2693) P1984 W1984 B1984
      (by decide +kernel) (by decide +kernel) rfl T1984),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1559) P1985 W1985 B1985
      (by decide +kernel) (by decide +kernel) rfl T1985),
    Or.inl (PublishedFull.of_table (stencil models[9]! 1721) P1986 W1986 B1986
      (by decide +kernel) (by decide +kernel) rfl T1986),
    Or.inl (PublishedFull.of_table (stencil models[9]! 3665) P1987 W1987 B1987
      (by decide +kernel) (by decide +kernel) rfl T1987),
    Or.inl (PublishedFull.of_table (stencil models[9]! 8039) P1988 W1988 B1988
      (by decide +kernel) (by decide +kernel) rfl T1988),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4421) P1989 W1989 B1989
      (by decide +kernel) (by decide +kernel) rfl T1989),
    Or.inl (PublishedFull.of_table (stencil models[9]! 4637) P1990 W1990 B1990
      (by decide +kernel) (by decide +kernel) rfl T1990),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests9Page7
