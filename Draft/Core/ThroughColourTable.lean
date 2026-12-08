import Draft.Core.ThroughColours0
import Draft.Core.ThroughColours1
import Draft.Core.ThroughColours2
import Draft.Core.ThroughColours3
import Draft.Core.ThroughColours4
import Draft.Core.ThroughColours5
import Draft.Core.ThroughColours6
import Draft.Core.ThroughColours7

/-! The three choices cover the complete seven-bit orientation word. -/

namespace Seven.Through.Colour
open LimbMasks

theorem choices (s : Signs) : ∃ a, checked library s a = true := by
  fin_cases s
  · exact orientation0
  · exact orientation1
  · exact orientation2
  · exact orientation3
  · exact orientation4
  · exact orientation5
  · exact orientation6
  · exact orientation7
  · exact orientation8
  · exact orientation9
  · exact orientation10
  · exact orientation11
  · exact orientation12
  · exact orientation13
  · exact orientation14
  · exact orientation15
  · exact orientation16
  · exact orientation17
  · exact orientation18
  · exact orientation19
  · exact orientation20
  · exact orientation21
  · exact orientation22
  · exact orientation23
  · exact orientation24
  · exact orientation25
  · exact orientation26
  · exact orientation27
  · exact orientation28
  · exact orientation29
  · exact orientation30
  · exact orientation31
  · exact orientation32
  · exact orientation33
  · exact orientation34
  · exact orientation35
  · exact orientation36
  · exact orientation37
  · exact orientation38
  · exact orientation39
  · exact orientation40
  · exact orientation41
  · exact orientation42
  · exact orientation43
  · exact orientation44
  · exact orientation45
  · exact orientation46
  · exact orientation47
  · exact orientation48
  · exact orientation49
  · exact orientation50
  · exact orientation51
  · exact orientation52
  · exact orientation53
  · exact orientation54
  · exact orientation55
  · exact orientation56
  · exact orientation57
  · exact orientation58
  · exact orientation59
  · exact orientation60
  · exact orientation61
  · exact orientation62
  · exact orientation63
  · exact orientation64
  · exact orientation65
  · exact orientation66
  · exact orientation67
  · exact orientation68
  · exact orientation69
  · exact orientation70
  · exact orientation71
  · exact orientation72
  · exact orientation73
  · exact orientation74
  · exact orientation75
  · exact orientation76
  · exact orientation77
  · exact orientation78
  · exact orientation79
  · exact orientation80
  · exact orientation81
  · exact orientation82
  · exact orientation83
  · exact orientation84
  · exact orientation85
  · exact orientation86
  · exact orientation87
  · exact orientation88
  · exact orientation89
  · exact orientation90
  · exact orientation91
  · exact orientation92
  · exact orientation93
  · exact orientation94
  · exact orientation95
  · exact orientation96
  · exact orientation97
  · exact orientation98
  · exact orientation99
  · exact orientation100
  · exact orientation101
  · exact orientation102
  · exact orientation103
  · exact orientation104
  · exact orientation105
  · exact orientation106
  · exact orientation107
  · exact orientation108
  · exact orientation109
  · exact orientation110
  · exact orientation111
  · exact orientation112
  · exact orientation113
  · exact orientation114
  · exact orientation115
  · exact orientation116
  · exact orientation117
  · exact orientation118
  · exact orientation119
  · exact orientation120
  · exact orientation121
  · exact orientation122
  · exact orientation123
  · exact orientation124
  · exact orientation125
  · exact orientation126
  · exact orientation127

end Seven.Through.Colour
