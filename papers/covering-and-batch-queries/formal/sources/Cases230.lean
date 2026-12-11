import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B230_5
private def p12 : Dom 2 3 false := ⟨12,by decide⟩
private def p13 : Dom 2 3 false := ⟨13,by decide⟩
private def p24 : Dom 2 3 false := ⟨24,by decide⟩
private def p26 : Dom 2 3 false := ⟨26,by decide⟩
private def p34 : Dom 2 3 false := ⟨34,by decide⟩
private def p39 : Dom 2 3 false := ⟨39,by decide⟩
private def p46 : Dom 2 3 false := ⟨46,by decide⟩
private def p58 : Dom 2 3 false := ⟨58,by decide⟩
private def p64 : Dom 2 3 false := ⟨64,by decide⟩
private def p70 : Dom 2 3 false := ⟨70,by decide⟩
private def p75 : Dom 2 3 false := ⟨75,by decide⟩
private def p85 : Dom 2 3 false := ⟨85,by decide⟩
private def p88 : Dom 2 3 false := ⟨88,by decide⟩
private def p119 : Dom 2 3 false := ⟨119,by decide⟩
private def p120 : Dom 2 3 false := ⟨120,by decide⟩
private def p123 : Dom 2 3 false := ⟨123,by decide⟩
private def p126 : Dom 2 3 false := ⟨126,by decide⟩
private def p131 : Dom 2 3 false := ⟨131,by decide⟩
private def p148 : Dom 2 3 false := ⟨148,by decide⟩
private def p153 : Dom 2 3 false := ⟨153,by decide⟩
private def p162 : Dom 2 3 false := ⟨162,by decide⟩
private def p193 : Dom 2 3 false := ⟨193,by decide⟩
private def p202 : Dom 2 3 false := ⟨202,by decide⟩
private def p204 : Dom 2 3 false := ⟨204,by decide⟩
private def p223 : Dom 2 3 false := ⟨223,by decide⟩
private def p224 : Dom 2 3 false := ⟨224,by decide⟩
private def p234 : Dom 2 3 false := ⟨234,by decide⟩
private def p239 : Dom 2 3 false := ⟨239,by decide⟩
private def p244 : Dom 2 3 false := ⟨244,by decide⟩
private def p247 : Dom 2 3 false := ⟨247,by decide⟩
private def p248 : Dom 2 3 false := ⟨248,by decide⟩
private def p276 : Dom 2 3 false := ⟨276,by decide⟩
private def p278 : Dom 2 3 false := ⟨278,by decide⟩
private def p295 : Dom 2 3 false := ⟨295,by decide⟩
private def p297 : Dom 2 3 false := ⟨297,by decide⟩
private def p308 : Dom 2 3 false := ⟨308,by decide⟩
private def p330 : Dom 2 3 false := ⟨330,by decide⟩
private def p333 : Dom 2 3 false := ⟨333,by decide⟩
private def p339 : Dom 2 3 false := ⟨339,by decide⟩
private def p341 : Dom 2 3 false := ⟨341,by decide⟩
private def p381 : Dom 2 3 false := ⟨381,by decide⟩
private def p397 : Dom 2 3 false := ⟨397,by decide⟩
private def p405 : Dom 2 3 false := ⟨405,by decide⟩
private def p408 : Dom 2 3 false := ⟨408,by decide⟩
private def p427 : Dom 2 3 false := ⟨427,by decide⟩
private def p435 : Dom 2 3 false := ⟨435,by decide⟩
private def p440 : Dom 2 3 false := ⟨440,by decide⟩
private def p447 : Dom 2 3 false := ⟨447,by decide⟩
private def p448 : Dom 2 3 false := ⟨448,by decide⟩
private def p449 : Dom 2 3 false := ⟨449,by decide⟩
private def p454 : Dom 2 3 false := ⟨454,by decide⟩
private def p455 : Dom 2 3 false := ⟨455,by decide⟩
private def p458 : Dom 2 3 false := ⟨458,by decide⟩
private def p467 : Dom 2 3 false := ⟨467,by decide⟩
private def p468 : Dom 2 3 false := ⟨468,by decide⟩
private def p489 : Dom 2 3 false := ⟨489,by decide⟩
private def p497 : Dom 2 3 false := ⟨497,by decide⟩
private def p509 : Dom 2 3 false := ⟨509,by decide⟩
private def p510 : Dom 2 3 false := ⟨510,by decide⟩
private def p535 : Dom 2 3 false := ⟨535,by decide⟩
private def p544 : Dom 2 3 false := ⟨544,by decide⟩
private def p570 : Dom 2 3 false := ⟨570,by decide⟩
private def p577 : Dom 2 3 false := ⟨577,by decide⟩
private def p588 : Dom 2 3 false := ⟨588,by decide⟩
private def p595 : Dom 2 3 false := ⟨595,by decide⟩
private def p596 : Dom 2 3 false := ⟨596,by decide⟩
private def p608 : Dom 2 3 false := ⟨608,by decide⟩
private def p617 : Dom 2 3 false := ⟨617,by decide⟩
private def p641 : Dom 2 3 false := ⟨641,by decide⟩
private def p654 : Dom 2 3 false := ⟨654,by decide⟩
private def p666 : Dom 2 3 false := ⟨666,by decide⟩
private def p681 : Dom 2 3 false := ⟨681,by decide⟩
private def p686 : Dom 2 3 false := ⟨686,by decide⟩
private def p689 : Dom 2 3 false := ⟨689,by decide⟩
private def p694 : Dom 2 3 false := ⟨694,by decide⟩
private def p711 : Dom 2 3 false := ⟨711,by decide⟩
private def p717 : Dom 2 3 false := ⟨717,by decide⟩
private def p724 : Dom 2 3 false := ⟨724,by decide⟩
private def p725 : Dom 2 3 false := ⟨725,by decide⟩
private def p746 : Dom 2 3 false := ⟨746,by decide⟩
private def p760 : Dom 2 3 false := ⟨760,by decide⟩
private def p780 : Dom 2 3 false := ⟨780,by decide⟩
private def p781 : Dom 2 3 false := ⟨781,by decide⟩
private def p789 : Dom 2 3 false := ⟨789,by decide⟩
private def p792 : Dom 2 3 false := ⟨792,by decide⟩
private def p811 : Dom 2 3 false := ⟨811,by decide⟩
private def p814 : Dom 2 3 false := ⟨814,by decide⟩
private def p822 : Dom 2 3 false := ⟨822,by decide⟩
private def p832 : Dom 2 3 false := ⟨832,by decide⟩
private def p863 : Dom 2 3 false := ⟨863,by decide⟩
private def p864 : Dom 2 3 false := ⟨864,by decide⟩
private def p869 : Dom 2 3 false := ⟨869,by decide⟩
private def p874 : Dom 2 3 false := ⟨874,by decide⟩
private def p879 : Dom 2 3 false := ⟨879,by decide⟩
private def p887 : Dom 2 3 false := ⟨887,by decide⟩
private def p909 : Dom 2 3 false := ⟨909,by decide⟩
private def p933 : Dom 2 3 false := ⟨933,by decide⟩
private def p954 : Dom 2 3 false := ⟨954,by decide⟩
private def p957 : Dom 2 3 false := ⟨957,by decide⟩
private def p961 : Dom 2 3 false := ⟨961,by decide⟩
private def p967 : Dom 2 3 false := ⟨967,by decide⟩
private def p979 : Dom 2 3 false := ⟨979,by decide⟩
private def p980 : Dom 2 3 false := ⟨980,by decide⟩
private def p992 : Dom 2 3 false := ⟨992,by decide⟩
private def p998 : Dom 2 3 false := ⟨998,by decide⟩
private def p1007 : Dom 2 3 false := ⟨1007,by decide⟩
private def p1012 : Dom 2 3 false := ⟨1012,by decide⟩
private def blocks : List (Block (Dom 2 3 false)) := [
  [(p544,p617),(p654,p711)],
  [(p202,p449),(p686,p933)],
  [(p131,p223),(p811,p887)],
  [(p239,p397),(p588,p814)],
  [(p440,p468),(p780,p864)],
  [(p126,p297),(p689,p998)],
  [(p75,p247),(p341,p489)],
  [(p70,p381),(p641,p954)],
  [(p58,p248),(p535,p725)],
  [(p333,p454),(p822,p957)],
  [(p26,p153),(p278,p405)],
  [(p330,p467),(p596,p717)],
  [(p148,p447),(p746,p961)],
  [(p13,p408),(p577,p980)],
  [(p497,p510),(p869,p874)],
  [(p85,p193),(p339,p455)],
  [(p234,p308),(p595,p909)],
  [(p24,p204),(p276,p448)],
  [(p34,p88),(p789,p879)],
  [(p12,p224),(p792,p1012)],
  [(p120,p244),(p295,p427)],
  [(p666,p681),(p979,p992)],
  [(p608,p760),(p863,p967)],
  [(p64,p119),(p458,p509)],
  [(p123,p153),(p781,p1007)],
  [(p46,p162),(p570,p694)],
  [(p39,p435),(p724,p832)]]
theorem hard : HardOne (@project 2 3 false) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B230_5
namespace B230_24
private def p61 : Dom 2 3 false := ⟨61,by decide⟩
private def p65 : Dom 2 3 false := ⟨65,by decide⟩
private def p82 : Dom 2 3 false := ⟨82,by decide⟩
private def p85 : Dom 2 3 false := ⟨85,by decide⟩
private def p95 : Dom 2 3 false := ⟨95,by decide⟩
private def p96 : Dom 2 3 false := ⟨96,by decide⟩
private def p111 : Dom 2 3 false := ⟨111,by decide⟩
private def p116 : Dom 2 3 false := ⟨116,by decide⟩
private def p126 : Dom 2 3 false := ⟨126,by decide⟩
private def p130 : Dom 2 3 false := ⟨130,by decide⟩
private def p141 : Dom 2 3 false := ⟨141,by decide⟩
private def p148 : Dom 2 3 false := ⟨148,by decide⟩
private def p150 : Dom 2 3 false := ⟨150,by decide⟩
private def p151 : Dom 2 3 false := ⟨151,by decide⟩
private def p152 : Dom 2 3 false := ⟨152,by decide⟩
private def p174 : Dom 2 3 false := ⟨174,by decide⟩
private def p179 : Dom 2 3 false := ⟨179,by decide⟩
private def p193 : Dom 2 3 false := ⟨193,by decide⟩
private def p217 : Dom 2 3 false := ⟨217,by decide⟩
private def p222 : Dom 2 3 false := ⟨222,by decide⟩
private def p233 : Dom 2 3 false := ⟨233,by decide⟩
private def p244 : Dom 2 3 false := ⟨244,by decide⟩
private def p248 : Dom 2 3 false := ⟨248,by decide⟩
private def p254 : Dom 2 3 false := ⟨254,by decide⟩
private def p268 : Dom 2 3 false := ⟨268,by decide⟩
private def p269 : Dom 2 3 false := ⟨269,by decide⟩
private def p271 : Dom 2 3 false := ⟨271,by decide⟩
private def p277 : Dom 2 3 false := ⟨277,by decide⟩
private def p279 : Dom 2 3 false := ⟨279,by decide⟩
private def p302 : Dom 2 3 false := ⟨302,by decide⟩
private def p330 : Dom 2 3 false := ⟨330,by decide⟩
private def p331 : Dom 2 3 false := ⟨331,by decide⟩
private def p344 : Dom 2 3 false := ⟨344,by decide⟩
private def p345 : Dom 2 3 false := ⟨345,by decide⟩
private def p350 : Dom 2 3 false := ⟨350,by decide⟩
private def p351 : Dom 2 3 false := ⟨351,by decide⟩
private def p370 : Dom 2 3 false := ⟨370,by decide⟩
private def p381 : Dom 2 3 false := ⟨381,by decide⟩
private def p385 : Dom 2 3 false := ⟨385,by decide⟩
private def p397 : Dom 2 3 false := ⟨397,by decide⟩
private def p398 : Dom 2 3 false := ⟨398,by decide⟩
private def p404 : Dom 2 3 false := ⟨404,by decide⟩
private def p409 : Dom 2 3 false := ⟨409,by decide⟩
private def p410 : Dom 2 3 false := ⟨410,by decide⟩
private def p411 : Dom 2 3 false := ⟨411,by decide⟩
private def p454 : Dom 2 3 false := ⟨454,by decide⟩
private def p455 : Dom 2 3 false := ⟨455,by decide⟩
private def p466 : Dom 2 3 false := ⟨466,by decide⟩
private def p483 : Dom 2 3 false := ⟨483,by decide⟩
private def p497 : Dom 2 3 false := ⟨497,by decide⟩
private def p515 : Dom 2 3 false := ⟨515,by decide⟩
private def p537 : Dom 2 3 false := ⟨537,by decide⟩
private def p544 : Dom 2 3 false := ⟨544,by decide⟩
private def p568 : Dom 2 3 false := ⟨568,by decide⟩
private def p570 : Dom 2 3 false := ⟨570,by decide⟩
private def p608 : Dom 2 3 false := ⟨608,by decide⟩
private def p617 : Dom 2 3 false := ⟨617,by decide⟩
private def p618 : Dom 2 3 false := ⟨618,by decide⟩
private def p628 : Dom 2 3 false := ⟨628,by decide⟩
private def p637 : Dom 2 3 false := ⟨637,by decide⟩
private def p638 : Dom 2 3 false := ⟨638,by decide⟩
private def p666 : Dom 2 3 false := ⟨666,by decide⟩
private def p672 : Dom 2 3 false := ⟨672,by decide⟩
private def p677 : Dom 2 3 false := ⟨677,by decide⟩
private def p684 : Dom 2 3 false := ⟨684,by decide⟩
private def p692 : Dom 2 3 false := ⟨692,by decide⟩
private def p703 : Dom 2 3 false := ⟨703,by decide⟩
private def p725 : Dom 2 3 false := ⟨725,by decide⟩
private def p729 : Dom 2 3 false := ⟨729,by decide⟩
private def p741 : Dom 2 3 false := ⟨741,by decide⟩
private def p746 : Dom 2 3 false := ⟨746,by decide⟩
private def p751 : Dom 2 3 false := ⟨751,by decide⟩
private def p754 : Dom 2 3 false := ⟨754,by decide⟩
private def p760 : Dom 2 3 false := ⟨760,by decide⟩
private def p769 : Dom 2 3 false := ⟨769,by decide⟩
private def p771 : Dom 2 3 false := ⟨771,by decide⟩
private def p782 : Dom 2 3 false := ⟨782,by decide⟩
private def p807 : Dom 2 3 false := ⟨807,by decide⟩
private def p811 : Dom 2 3 false := ⟨811,by decide⟩
private def p812 : Dom 2 3 false := ⟨812,by decide⟩
private def p819 : Dom 2 3 false := ⟨819,by decide⟩
private def p820 : Dom 2 3 false := ⟨820,by decide⟩
private def p831 : Dom 2 3 false := ⟨831,by decide⟩
private def p838 : Dom 2 3 false := ⟨838,by decide⟩
private def p850 : Dom 2 3 false := ⟨850,by decide⟩
private def p869 : Dom 2 3 false := ⟨869,by decide⟩
private def p870 : Dom 2 3 false := ⟨870,by decide⟩
private def p874 : Dom 2 3 false := ⟨874,by decide⟩
private def p879 : Dom 2 3 false := ⟨879,by decide⟩
private def p897 : Dom 2 3 false := ⟨897,by decide⟩
private def p899 : Dom 2 3 false := ⟨899,by decide⟩
private def p909 : Dom 2 3 false := ⟨909,by decide⟩
private def p921 : Dom 2 3 false := ⟨921,by decide⟩
private def p930 : Dom 2 3 false := ⟨930,by decide⟩
private def p935 : Dom 2 3 false := ⟨935,by decide⟩
private def p947 : Dom 2 3 false := ⟨947,by decide⟩
private def p959 : Dom 2 3 false := ⟨959,by decide⟩
private def p970 : Dom 2 3 false := ⟨970,by decide⟩
private def p973 : Dom 2 3 false := ⟨973,by decide⟩
private def p992 : Dom 2 3 false := ⟨992,by decide⟩
private def p1001 : Dom 2 3 false := ⟨1001,by decide⟩
private def p1021 : Dom 2 3 false := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 2 3 false)) := [
  [(p130,p152),(p385,p411)],
  [(p65,p148),(p618,p703)],
  [(p344,p404),(p617,p677)],
  [(p222,p398),(p570,p874)],
  [(p141,p302),(p544,p899)],
  [(p269,p381),(p666,p746)],
  [(p268,p351),(p921,p970)],
  [(p126,p483),(p760,p869)],
  [(p82,p174),(p537,p741)],
  [(p151,p466),(p684,p1001)],
  [(p217,p279),(p515,p973)],
  [(p179,p454),(p628,p769)],
  [(p331,p455),(p638,p754)],
  [(p95,p150),(p820,p1021)],
  [(p244,p248),(p897,p909)],
  [(p61,p85),(p409,p497)],
  [(p608,p751),(p879,p992)],
  [(p330,p345),(p812,p831)],
  [(p277,p397),(p807,p959)],
  [(p111,p254),(p819,p930)],
  [(p96,p116),(p935,p947)],
  [(p233,p410),(p637,p782)],
  [(p193,p370),(p725,p870)],
  [(p271,p350),(p771,p850)],
  [(p692,p729),(p811,p838)],
  [(p568,p672),(p769,p921)]]
theorem hard : HardOne (@project 2 3 false) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B230_24
end C03FiveFormal
