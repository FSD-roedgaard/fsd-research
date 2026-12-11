import FreeEndSBlock0
import FreeEndSBlock1
import FreeEndSBlock2
import FreeEndSBlock3
import FreeEndSBlock4
import FreeEndSBlock5
import FreeEndSBlock6
import FreeEndSBlock7
open Recovery.FastJoin Recovery.TopologyAdapter Recovery.Quadratic Recovery.CoeffKernel
namespace FreeEndS
open CoeffEndS
set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem groups : ∀k:Fin 64,groupAt k.val=true:=by
  intro k;fin_cases k
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16
  · exact group17
  · exact group18
  · exact group19
  · exact group20
  · exact group21
  · exact group22
  · exact group23
  · exact group24
  · exact group25
  · exact group26
  · exact group27
  · exact group28
  · exact group29
  · exact group30
  · exact group31
  · exact group32
  · exact group33
  · exact group34
  · exact group35
  · exact group36
  · exact group37
  · exact group38
  · exact group39
  · exact group40
  · exact group41
  · exact group42
  · exact group43
  · exact group44
  · exact group45
  · exact group46
  · exact group47
  · exact group48
  · exact group49
  · exact group50
  · exact group51
  · exact group52
  · exact group53
  · exact group54
  · exact group55
  · exact group56
  · exact group57
  · exact group58
  · exact group59
  · exact group60
  · exact group61
  · exact group62
  · exact group63
theorem allFreeCoeff (i:Fin 3070) : coeffOK i.val=true:=group_sound CoeffEndS.hs WordTopology.fibChunks CoeffEndS.coefChunks fw cw groups i
#print axioms allFreeCoeff
end FreeEndS
