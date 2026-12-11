import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B220_5
private def p16 : Dom 2 2 false := ⟨16,by decide⟩
private def p19 : Dom 2 2 false := ⟨19,by decide⟩
private def p32 : Dom 2 2 false := ⟨32,by decide⟩
private def p48 : Dom 2 2 false := ⟨48,by decide⟩
private def p57 : Dom 2 2 false := ⟨57,by decide⟩
private def p87 : Dom 2 2 false := ⟨87,by decide⟩
private def p99 : Dom 2 2 false := ⟨99,by decide⟩
private def p111 : Dom 2 2 false := ⟨111,by decide⟩
private def p117 : Dom 2 2 false := ⟨117,by decide⟩
private def p122 : Dom 2 2 false := ⟨122,by decide⟩
private def p130 : Dom 2 2 false := ⟨130,by decide⟩
private def p158 : Dom 2 2 false := ⟨158,by decide⟩
private def p165 : Dom 2 2 false := ⟨165,by decide⟩
private def p181 : Dom 2 2 false := ⟨181,by decide⟩
private def p219 : Dom 2 2 false := ⟨219,by decide⟩
private def p233 : Dom 2 2 false := ⟨233,by decide⟩
private def p236 : Dom 2 2 false := ⟨236,by decide⟩
private def p255 : Dom 2 2 false := ⟨255,by decide⟩
private def p258 : Dom 2 2 false := ⟨258,by decide⟩
private def p271 : Dom 2 2 false := ⟨271,by decide⟩
private def p273 : Dom 2 2 false := ⟨273,by decide⟩
private def p286 : Dom 2 2 false := ⟨286,by decide⟩
private def p287 : Dom 2 2 false := ⟨287,by decide⟩
private def p297 : Dom 2 2 false := ⟨297,by decide⟩
private def p309 : Dom 2 2 false := ⟨309,by decide⟩
private def p316 : Dom 2 2 false := ⟨316,by decide⟩
private def p321 : Dom 2 2 false := ⟨321,by decide⟩
private def p331 : Dom 2 2 false := ⟨331,by decide⟩
private def p333 : Dom 2 2 false := ⟨333,by decide⟩
private def p336 : Dom 2 2 false := ⟨336,by decide⟩
private def p347 : Dom 2 2 false := ⟨347,by decide⟩
private def p352 : Dom 2 2 false := ⟨352,by decide⟩
private def p361 : Dom 2 2 false := ⟨361,by decide⟩
private def p374 : Dom 2 2 false := ⟨374,by decide⟩
private def p377 : Dom 2 2 false := ⟨377,by decide⟩
private def p380 : Dom 2 2 false := ⟨380,by decide⟩
private def p398 : Dom 2 2 false := ⟨398,by decide⟩
private def p400 : Dom 2 2 false := ⟨400,by decide⟩
private def p413 : Dom 2 2 false := ⟨413,by decide⟩
private def p416 : Dom 2 2 false := ⟨416,by decide⟩
private def p428 : Dom 2 2 false := ⟨428,by decide⟩
private def p441 : Dom 2 2 false := ⟨441,by decide⟩
private def p454 : Dom 2 2 false := ⟨454,by decide⟩
private def p459 : Dom 2 2 false := ⟨459,by decide⟩
private def p461 : Dom 2 2 false := ⟨461,by decide⟩
private def p475 : Dom 2 2 false := ⟨475,by decide⟩
private def p476 : Dom 2 2 false := ⟨476,by decide⟩
private def p480 : Dom 2 2 false := ⟨480,by decide⟩
private def p492 : Dom 2 2 false := ⟨492,by decide⟩
private def p495 : Dom 2 2 false := ⟨495,by decide⟩
private def p499 : Dom 2 2 false := ⟨499,by decide⟩
private def p501 : Dom 2 2 false := ⟨501,by decide⟩
private def p508 : Dom 2 2 false := ⟨508,by decide⟩
private def p525 : Dom 2 2 false := ⟨525,by decide⟩
private def p530 : Dom 2 2 false := ⟨530,by decide⟩
private def p541 : Dom 2 2 false := ⟨541,by decide⟩
private def p558 : Dom 2 2 false := ⟨558,by decide⟩
private def p599 : Dom 2 2 false := ⟨599,by decide⟩
private def p604 : Dom 2 2 false := ⟨604,by decide⟩
private def p611 : Dom 2 2 false := ⟨611,by decide⟩
private def p613 : Dom 2 2 false := ⟨613,by decide⟩
private def p617 : Dom 2 2 false := ⟨617,by decide⟩
private def p641 : Dom 2 2 false := ⟨641,by decide⟩
private def p642 : Dom 2 2 false := ⟨642,by decide⟩
private def p654 : Dom 2 2 false := ⟨654,by decide⟩
private def p659 : Dom 2 2 false := ⟨659,by decide⟩
private def p684 : Dom 2 2 false := ⟨684,by decide⟩
private def p697 : Dom 2 2 false := ⟨697,by decide⟩
private def p733 : Dom 2 2 false := ⟨733,by decide⟩
private def p757 : Dom 2 2 false := ⟨757,by decide⟩
private def p761 : Dom 2 2 false := ⟨761,by decide⟩
private def p764 : Dom 2 2 false := ⟨764,by decide⟩
private def p768 : Dom 2 2 false := ⟨768,by decide⟩
private def p769 : Dom 2 2 false := ⟨769,by decide⟩
private def p770 : Dom 2 2 false := ⟨770,by decide⟩
private def p786 : Dom 2 2 false := ⟨786,by decide⟩
private def p796 : Dom 2 2 false := ⟨796,by decide⟩
private def p821 : Dom 2 2 false := ⟨821,by decide⟩
private def p825 : Dom 2 2 false := ⟨825,by decide⟩
private def p830 : Dom 2 2 false := ⟨830,by decide⟩
private def p844 : Dom 2 2 false := ⟨844,by decide⟩
private def p845 : Dom 2 2 false := ⟨845,by decide⟩
private def p864 : Dom 2 2 false := ⟨864,by decide⟩
private def p885 : Dom 2 2 false := ⟨885,by decide⟩
private def p889 : Dom 2 2 false := ⟨889,by decide⟩
private def p890 : Dom 2 2 false := ⟨890,by decide⟩
private def p895 : Dom 2 2 false := ⟨895,by decide⟩
private def p914 : Dom 2 2 false := ⟨914,by decide⟩
private def p915 : Dom 2 2 false := ⟨915,by decide⟩
private def p928 : Dom 2 2 false := ⟨928,by decide⟩
private def p937 : Dom 2 2 false := ⟨937,by decide⟩
private def p940 : Dom 2 2 false := ⟨940,by decide⟩
private def p942 : Dom 2 2 false := ⟨942,by decide⟩
private def p944 : Dom 2 2 false := ⟨944,by decide⟩
private def p953 : Dom 2 2 false := ⟨953,by decide⟩
private def p955 : Dom 2 2 false := ⟨955,by decide⟩
private def p966 : Dom 2 2 false := ⟨966,by decide⟩
private def p967 : Dom 2 2 false := ⟨967,by decide⟩
private def p986 : Dom 2 2 false := ⟨986,by decide⟩
private def p987 : Dom 2 2 false := ⟨987,by decide⟩
private def p997 : Dom 2 2 false := ⟨997,by decide⟩
private def p1002 : Dom 2 2 false := ⟨1002,by decide⟩
private def p1008 : Dom 2 2 false := ⟨1008,by decide⟩
private def p1013 : Dom 2 2 false := ⟨1013,by decide⟩
private def blocks : List (Block (Dom 2 2 false)) := [
  [(p821,p864),(p928,p1013)],
  [(p32,p111),(p416,p495)],
  [(p181,p352),(p530,p967)],
  [(p286,p501),(p889,p914)],
  [(p117,p361),(p684,p944)],
  [(p57,p165),(p613,p761)],
  [(p233,p273),(p541,p997)],
  [(p333,p499),(p611,p733)],
  [(p117,p316),(p654,p967)],
  [(p617,p641),(p770,p1002)],
  [(p331,p380),(p475,p492)],
  [(p642,p757),(p940,p987)],
  [(p336,p454),(p844,p986)],
  [(p48,p508),(p697,p885)],
  [(p130,p158),(p768,p796)],
  [(p287,p400),(p895,p1008)],
  [(p309,p377),(p428,p480)],
  [(p16,p19),(p889,p890)],
  [(p258,p374),(p825,p845)],
  [(p122,p255),(p830,p955)],
  [(p297,p347),(p558,p604)],
  [(p459,p476),(p942,p953)],
  [(p525,p764),(p769,p1008)],
  [(p99,p413),(p599,p937)],
  [(p87,p219),(p321,p461)],
  [(p236,p441),(p659,p966)],
  [(p271,p398),(p786,p915)]]
theorem hard : HardOne (@project 2 2 false) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B220_5
namespace B220_24
private def p34 : Dom 2 2 false := ⟨34,by decide⟩
private def p50 : Dom 2 2 false := ⟨50,by decide⟩
private def p59 : Dom 2 2 false := ⟨59,by decide⟩
private def p96 : Dom 2 2 false := ⟨96,by decide⟩
private def p99 : Dom 2 2 false := ⟨99,by decide⟩
private def p102 : Dom 2 2 false := ⟨102,by decide⟩
private def p111 : Dom 2 2 false := ⟨111,by decide⟩
private def p112 : Dom 2 2 false := ⟨112,by decide⟩
private def p121 : Dom 2 2 false := ⟨121,by decide⟩
private def p127 : Dom 2 2 false := ⟨127,by decide⟩
private def p146 : Dom 2 2 false := ⟨146,by decide⟩
private def p147 : Dom 2 2 false := ⟨147,by decide⟩
private def p156 : Dom 2 2 false := ⟨156,by decide⟩
private def p159 : Dom 2 2 false := ⟨159,by decide⟩
private def p171 : Dom 2 2 false := ⟨171,by decide⟩
private def p174 : Dom 2 2 false := ⟨174,by decide⟩
private def p193 : Dom 2 2 false := ⟨193,by decide⟩
private def p236 : Dom 2 2 false := ⟨236,by decide⟩
private def p239 : Dom 2 2 false := ⟨239,by decide⟩
private def p240 : Dom 2 2 false := ⟨240,by decide⟩
private def p243 : Dom 2 2 false := ⟨243,by decide⟩
private def p245 : Dom 2 2 false := ⟨245,by decide⟩
private def p269 : Dom 2 2 false := ⟨269,by decide⟩
private def p272 : Dom 2 2 false := ⟨272,by decide⟩
private def p284 : Dom 2 2 false := ⟨284,by decide⟩
private def p295 : Dom 2 2 false := ⟨295,by decide⟩
private def p299 : Dom 2 2 false := ⟨299,by decide⟩
private def p306 : Dom 2 2 false := ⟨306,by decide⟩
private def p311 : Dom 2 2 false := ⟨311,by decide⟩
private def p327 : Dom 2 2 false := ⟨327,by decide⟩
private def p331 : Dom 2 2 false := ⟨331,by decide⟩
private def p337 : Dom 2 2 false := ⟨337,by decide⟩
private def p352 : Dom 2 2 false := ⟨352,by decide⟩
private def p355 : Dom 2 2 false := ⟨355,by decide⟩
private def p377 : Dom 2 2 false := ⟨377,by decide⟩
private def p378 : Dom 2 2 false := ⟨378,by decide⟩
private def p380 : Dom 2 2 false := ⟨380,by decide⟩
private def p384 : Dom 2 2 false := ⟨384,by decide⟩
private def p400 : Dom 2 2 false := ⟨400,by decide⟩
private def p413 : Dom 2 2 false := ⟨413,by decide⟩
private def p427 : Dom 2 2 false := ⟨427,by decide⟩
private def p439 : Dom 2 2 false := ⟨439,by decide⟩
private def p443 : Dom 2 2 false := ⟨443,by decide⟩
private def p455 : Dom 2 2 false := ⟨455,by decide⟩
private def p475 : Dom 2 2 false := ⟨475,by decide⟩
private def p480 : Dom 2 2 false := ⟨480,by decide⟩
private def p506 : Dom 2 2 false := ⟨506,by decide⟩
private def p527 : Dom 2 2 false := ⟨527,by decide⟩
private def p528 : Dom 2 2 false := ⟨528,by decide⟩
private def p531 : Dom 2 2 false := ⟨531,by decide⟩
private def p551 : Dom 2 2 false := ⟨551,by decide⟩
private def p567 : Dom 2 2 false := ⟨567,by decide⟩
private def p569 : Dom 2 2 false := ⟨569,by decide⟩
private def p574 : Dom 2 2 false := ⟨574,by decide⟩
private def p586 : Dom 2 2 false := ⟨586,by decide⟩
private def p611 : Dom 2 2 false := ⟨611,by decide⟩
private def p613 : Dom 2 2 false := ⟨613,by decide⟩
private def p620 : Dom 2 2 false := ⟨620,by decide⟩
private def p623 : Dom 2 2 false := ⟨623,by decide⟩
private def p627 : Dom 2 2 false := ⟨627,by decide⟩
private def p629 : Dom 2 2 false := ⟨629,by decide⟩
private def p630 : Dom 2 2 false := ⟨630,by decide⟩
private def p639 : Dom 2 2 false := ⟨639,by decide⟩
private def p643 : Dom 2 2 false := ⟨643,by decide⟩
private def p655 : Dom 2 2 false := ⟨655,by decide⟩
private def p668 : Dom 2 2 false := ⟨668,by decide⟩
private def p681 : Dom 2 2 false := ⟨681,by decide⟩
private def p695 : Dom 2 2 false := ⟨695,by decide⟩
private def p711 : Dom 2 2 false := ⟨711,by decide⟩
private def p731 : Dom 2 2 false := ⟨731,by decide⟩
private def p767 : Dom 2 2 false := ⟨767,by decide⟩
private def p807 : Dom 2 2 false := ⟨807,by decide⟩
private def p811 : Dom 2 2 false := ⟨811,by decide⟩
private def p833 : Dom 2 2 false := ⟨833,by decide⟩
private def p839 : Dom 2 2 false := ⟨839,by decide⟩
private def p855 : Dom 2 2 false := ⟨855,by decide⟩
private def p859 : Dom 2 2 false := ⟨859,by decide⟩
private def p861 : Dom 2 2 false := ⟨861,by decide⟩
private def p864 : Dom 2 2 false := ⟨864,by decide⟩
private def p892 : Dom 2 2 false := ⟨892,by decide⟩
private def p895 : Dom 2 2 false := ⟨895,by decide⟩
private def p908 : Dom 2 2 false := ⟨908,by decide⟩
private def p912 : Dom 2 2 false := ⟨912,by decide⟩
private def p924 : Dom 2 2 false := ⟨924,by decide⟩
private def p939 : Dom 2 2 false := ⟨939,by decide⟩
private def p951 : Dom 2 2 false := ⟨951,by decide⟩
private def p967 : Dom 2 2 false := ⟨967,by decide⟩
private def p976 : Dom 2 2 false := ⟨976,by decide⟩
private def p989 : Dom 2 2 false := ⟨989,by decide⟩
private def p992 : Dom 2 2 false := ⟨992,by decide⟩
private def p997 : Dom 2 2 false := ⟨997,by decide⟩
private def p1002 : Dom 2 2 false := ⟨1002,by decide⟩
private def p1017 : Dom 2 2 false := ⟨1017,by decide⟩
private def p1020 : Dom 2 2 false := ⟨1020,by decide⟩
private def blocks : List (Block (Dom 2 2 false)) := [
  [(p613,p639),(p839,p861)],
  [(p630,p668),(p833,p939)],
  [(p147,p327),(p611,p951)],
  [(p171,p355),(p695,p895)],
  [(p352,p439),(p859,p908)],
  [(p331,p443),(p627,p643)],
  [(p400,p480),(p655,p767)],
  [(p311,p427),(p892,p992)],
  [(p236,p272),(p620,p912)],
  [(p112,p156),(p811,p967)],
  [(p528,p731),(p855,p924)],
  [(p121,p243),(p337,p475)],
  [(p240,p306),(p574,p1020)],
  [(p50,p295),(p629,p864)],
  [(p99,p299),(p623,p807)],
  [(p527,p531),(p997,p1017)],
  [(p111,p147),(p380,p384)],
  [(p127,p193),(p377,p455)],
  [(p34,p59),(p551,p574)],
  [(p96,p378),(p711,p989)],
  [(p269,p413),(p569,p681)],
  [(p102,p506),(p630,p1002)],
  [(p174,p245),(p284,p327)],
  [(p146,p239),(p567,p586)],
  [(p146,p159),(p976,p989)]]
theorem hard : HardOne (@project 2 2 false) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B220_24
end C03FiveFormal
