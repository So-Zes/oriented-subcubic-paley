import Draft.Core.PentLimbReading
import Draft.Core.LimbTable
import Draft.Core.PentLimbDenseIndex
import Draft.Core.PentLimbWideIndex
import Draft.Core.PentLimbRows0
import Draft.Core.PentLimbRows1
import Draft.Core.PentLimbRows2
import Draft.Core.PentLimbRows3
import Draft.Core.PentLimbRows4
import Draft.Core.PentLimbRows5
import Draft.Core.PentLimbRows6
import Draft.Core.PentLimbRows7
import Draft.Core.PentLimbRows8
import Draft.Core.PentLimbRows9
import Draft.Core.PentLimbRows10
import Draft.Core.PentLimbRows11
import Draft.Core.PentLimbRows12
import Draft.Core.PentLimbRows13
import Draft.Core.PentLimbRows14
import Draft.Core.PentLimbRows15
import Draft.Core.PentLimbRows16
import Draft.Core.PentLimbRows17
import Draft.Core.PentLimbRows18
import Draft.Core.PentLimbRows19
import Draft.Core.PentLimbRows20
import Draft.Core.PentLimbRows21
import Draft.Core.PentLimbRows22
import Draft.Core.PentLimbRows23
import Draft.Core.PentLimbRows24
import Draft.Core.PentLimbRows25
import Draft.Core.PentLimbRows26
import Draft.Core.PentLimbRows27
import Draft.Core.PentLimbRows28
import Draft.Core.PentLimbRows29
import Draft.Core.PentLimbRows30
import Draft.Core.PentLimbRows31

/-! All 128 orientations of a three-site limb. -/

namespace Seven.ThreeLimb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def library : Library := by
  apply ofRows LimbMasks.library denseAt wideAt
  intro s
  rw [← check_words]
  fin_cases s
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127

end Seven.ThreeLimb
