import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B500_3
private def p0 : Dom 5 0 false := ⟨0,by decide⟩
private def p13 : Dom 5 0 false := ⟨13,by decide⟩
private def p27 : Dom 5 0 false := ⟨27,by decide⟩
private def p32 : Dom 5 0 false := ⟨32,by decide⟩
private def p36 : Dom 5 0 false := ⟨36,by decide⟩
private def p44 : Dom 5 0 false := ⟨44,by decide⟩
private def p56 : Dom 5 0 false := ⟨56,by decide⟩
private def p80 : Dom 5 0 false := ⟨80,by decide⟩
private def p84 : Dom 5 0 false := ⟨84,by decide⟩
private def p99 : Dom 5 0 false := ⟨99,by decide⟩
private def p103 : Dom 5 0 false := ⟨103,by decide⟩
private def p107 : Dom 5 0 false := ⟨107,by decide⟩
private def p123 : Dom 5 0 false := ⟨123,by decide⟩
private def p130 : Dom 5 0 false := ⟨130,by decide⟩
private def p146 : Dom 5 0 false := ⟨146,by decide⟩
private def p153 : Dom 5 0 false := ⟨153,by decide⟩
private def p154 : Dom 5 0 false := ⟨154,by decide⟩
private def p178 : Dom 5 0 false := ⟨178,by decide⟩
private def p181 : Dom 5 0 false := ⟨181,by decide⟩
private def p186 : Dom 5 0 false := ⟨186,by decide⟩
private def p193 : Dom 5 0 false := ⟨193,by decide⟩
private def p207 : Dom 5 0 false := ⟨207,by decide⟩
private def p208 : Dom 5 0 false := ⟨208,by decide⟩
private def p232 : Dom 5 0 false := ⟨232,by decide⟩
private def p243 : Dom 5 0 false := ⟨243,by decide⟩
private def p253 : Dom 5 0 false := ⟨253,by decide⟩
private def p275 : Dom 5 0 false := ⟨275,by decide⟩
private def p279 : Dom 5 0 false := ⟨279,by decide⟩
private def p292 : Dom 5 0 false := ⟨292,by decide⟩
private def p308 : Dom 5 0 false := ⟨308,by decide⟩
private def p319 : Dom 5 0 false := ⟨319,by decide⟩
private def p321 : Dom 5 0 false := ⟨321,by decide⟩
private def p325 : Dom 5 0 false := ⟨325,by decide⟩
private def p337 : Dom 5 0 false := ⟨337,by decide⟩
private def p346 : Dom 5 0 false := ⟨346,by decide⟩
private def p356 : Dom 5 0 false := ⟨356,by decide⟩
private def p372 : Dom 5 0 false := ⟨372,by decide⟩
private def p375 : Dom 5 0 false := ⟨375,by decide⟩
private def p381 : Dom 5 0 false := ⟨381,by decide⟩
private def p402 : Dom 5 0 false := ⟨402,by decide⟩
private def p448 : Dom 5 0 false := ⟨448,by decide⟩
private def p475 : Dom 5 0 false := ⟨475,by decide⟩
private def p485 : Dom 5 0 false := ⟨485,by decide⟩
private def p501 : Dom 5 0 false := ⟨501,by decide⟩
private def p511 : Dom 5 0 false := ⟨511,by decide⟩
private def p514 : Dom 5 0 false := ⟨514,by decide⟩
private def p520 : Dom 5 0 false := ⟨520,by decide⟩
private def p524 : Dom 5 0 false := ⟨524,by decide⟩
private def p556 : Dom 5 0 false := ⟨556,by decide⟩
private def p567 : Dom 5 0 false := ⟨567,by decide⟩
private def p569 : Dom 5 0 false := ⟨569,by decide⟩
private def p571 : Dom 5 0 false := ⟨571,by decide⟩
private def p580 : Dom 5 0 false := ⟨580,by decide⟩
private def p588 : Dom 5 0 false := ⟨588,by decide⟩
private def p602 : Dom 5 0 false := ⟨602,by decide⟩
private def p603 : Dom 5 0 false := ⟨603,by decide⟩
private def p620 : Dom 5 0 false := ⟨620,by decide⟩
private def p625 : Dom 5 0 false := ⟨625,by decide⟩
private def p626 : Dom 5 0 false := ⟨626,by decide⟩
private def p643 : Dom 5 0 false := ⟨643,by decide⟩
private def p649 : Dom 5 0 false := ⟨649,by decide⟩
private def p660 : Dom 5 0 false := ⟨660,by decide⟩
private def p662 : Dom 5 0 false := ⟨662,by decide⟩
private def p668 : Dom 5 0 false := ⟨668,by decide⟩
private def p669 : Dom 5 0 false := ⟨669,by decide⟩
private def p687 : Dom 5 0 false := ⟨687,by decide⟩
private def p692 : Dom 5 0 false := ⟨692,by decide⟩
private def p736 : Dom 5 0 false := ⟨736,by decide⟩
private def p739 : Dom 5 0 false := ⟨739,by decide⟩
private def p764 : Dom 5 0 false := ⟨764,by decide⟩
private def p770 : Dom 5 0 false := ⟨770,by decide⟩
private def p771 : Dom 5 0 false := ⟨771,by decide⟩
private def p773 : Dom 5 0 false := ⟨773,by decide⟩
private def p800 : Dom 5 0 false := ⟨800,by decide⟩
private def p804 : Dom 5 0 false := ⟨804,by decide⟩
private def p823 : Dom 5 0 false := ⟨823,by decide⟩
private def p828 : Dom 5 0 false := ⟨828,by decide⟩
private def p843 : Dom 5 0 false := ⟨843,by decide⟩
private def p847 : Dom 5 0 false := ⟨847,by decide⟩
private def p854 : Dom 5 0 false := ⟨854,by decide⟩
private def p873 : Dom 5 0 false := ⟨873,by decide⟩
private def p874 : Dom 5 0 false := ⟨874,by decide⟩
private def p882 : Dom 5 0 false := ⟨882,by decide⟩
private def p886 : Dom 5 0 false := ⟨886,by decide⟩
private def p888 : Dom 5 0 false := ⟨888,by decide⟩
private def p896 : Dom 5 0 false := ⟨896,by decide⟩
private def p898 : Dom 5 0 false := ⟨898,by decide⟩
private def p917 : Dom 5 0 false := ⟨917,by decide⟩
private def p920 : Dom 5 0 false := ⟨920,by decide⟩
private def p923 : Dom 5 0 false := ⟨923,by decide⟩
private def p928 : Dom 5 0 false := ⟨928,by decide⟩
private def p933 : Dom 5 0 false := ⟨933,by decide⟩
private def p940 : Dom 5 0 false := ⟨940,by decide⟩
private def p972 : Dom 5 0 false := ⟨972,by decide⟩
private def p978 : Dom 5 0 false := ⟨978,by decide⟩
private def p979 : Dom 5 0 false := ⟨979,by decide⟩
private def p980 : Dom 5 0 false := ⟨980,by decide⟩
private def p991 : Dom 5 0 false := ⟨991,by decide⟩
private def p1004 : Dom 5 0 false := ⟨1004,by decide⟩
private def p1009 : Dom 5 0 false := ⟨1009,by decide⟩
private def p1015 : Dom 5 0 false := ⟨1015,by decide⟩
private def p1019 : Dom 5 0 false := ⟨1019,by decide⟩
private def blocks : List (Block (Dom 5 0 false)) := [
  [(p279,p448),(p847,p920)],
  [(p308,p511),(p567,p764)],
  [(p36,p475),(p520,p1015)],
  [(p84,p243),(p843,p1004)],
  [(p687,p692),(p896,p923)],
  [(p580,p625),(p917,p928)],
  [(p0,p208),(p770,p978)],
  [(p649,p739),(p771,p873)],
  [(p107,p186),(p800,p1009)],
  [(p556,p602),(p662,p736)],
  [(p146,p153),(p823,p828)],
  [(p27,p321),(p524,p854)],
  [(p13,p80),(p181,p232)],
  [(p319,p485),(p773,p991)],
  [(p275,p325),(p804,p882)],
  [(p154,p356),(p660,p874)],
  [(p32,p130),(p886,p980)],
  [(p292,p337),(p569,p588)],
  [(p346,p381),(p898,p933)],
  [(p56,p375),(p668,p979)],
  [(p372,p501),(p514,p643)],
  [(p103,p193),(p571,p669)],
  [(p603,p620),(p972,p1019)],
  [(p27,p207),(p888,p940)],
  [(p123,p402),(p626,p923)],
  [(p44,p99),(p178,p253)]]
theorem hard : HardOne (@project 5 0 false) (query 3) := by
  apply check_hard _ _ blocks <;> decide
end B500_3
namespace B500_5
private def p17 : Dom 5 0 false := ⟨17,by decide⟩
private def p21 : Dom 5 0 false := ⟨21,by decide⟩
private def p22 : Dom 5 0 false := ⟨22,by decide⟩
private def p25 : Dom 5 0 false := ⟨25,by decide⟩
private def p27 : Dom 5 0 false := ⟨27,by decide⟩
private def p30 : Dom 5 0 false := ⟨30,by decide⟩
private def p44 : Dom 5 0 false := ⟨44,by decide⟩
private def p58 : Dom 5 0 false := ⟨58,by decide⟩
private def p60 : Dom 5 0 false := ⟨60,by decide⟩
private def p77 : Dom 5 0 false := ⟨77,by decide⟩
private def p85 : Dom 5 0 false := ⟨85,by decide⟩
private def p88 : Dom 5 0 false := ⟨88,by decide⟩
private def p116 : Dom 5 0 false := ⟨116,by decide⟩
private def p120 : Dom 5 0 false := ⟨120,by decide⟩
private def p123 : Dom 5 0 false := ⟨123,by decide⟩
private def p124 : Dom 5 0 false := ⟨124,by decide⟩
private def p139 : Dom 5 0 false := ⟨139,by decide⟩
private def p145 : Dom 5 0 false := ⟨145,by decide⟩
private def p162 : Dom 5 0 false := ⟨162,by decide⟩
private def p176 : Dom 5 0 false := ⟨176,by decide⟩
private def p181 : Dom 5 0 false := ⟨181,by decide⟩
private def p199 : Dom 5 0 false := ⟨199,by decide⟩
private def p209 : Dom 5 0 false := ⟨209,by decide⟩
private def p227 : Dom 5 0 false := ⟨227,by decide⟩
private def p238 : Dom 5 0 false := ⟨238,by decide⟩
private def p256 : Dom 5 0 false := ⟨256,by decide⟩
private def p259 : Dom 5 0 false := ⟨259,by decide⟩
private def p277 : Dom 5 0 false := ⟨277,by decide⟩
private def p308 : Dom 5 0 false := ⟨308,by decide⟩
private def p313 : Dom 5 0 false := ⟨313,by decide⟩
private def p331 : Dom 5 0 false := ⟨331,by decide⟩
private def p335 : Dom 5 0 false := ⟨335,by decide⟩
private def p340 : Dom 5 0 false := ⟨340,by decide⟩
private def p365 : Dom 5 0 false := ⟨365,by decide⟩
private def p378 : Dom 5 0 false := ⟨378,by decide⟩
private def p397 : Dom 5 0 false := ⟨397,by decide⟩
private def p401 : Dom 5 0 false := ⟨401,by decide⟩
private def p416 : Dom 5 0 false := ⟨416,by decide⟩
private def p418 : Dom 5 0 false := ⟨418,by decide⟩
private def p430 : Dom 5 0 false := ⟨430,by decide⟩
private def p439 : Dom 5 0 false := ⟨439,by decide⟩
private def p455 : Dom 5 0 false := ⟨455,by decide⟩
private def p483 : Dom 5 0 false := ⟨483,by decide⟩
private def p485 : Dom 5 0 false := ⟨485,by decide⟩
private def p490 : Dom 5 0 false := ⟨490,by decide⟩
private def p495 : Dom 5 0 false := ⟨495,by decide⟩
private def p502 : Dom 5 0 false := ⟨502,by decide⟩
private def p508 : Dom 5 0 false := ⟨508,by decide⟩
private def p511 : Dom 5 0 false := ⟨511,by decide⟩
private def p513 : Dom 5 0 false := ⟨513,by decide⟩
private def p519 : Dom 5 0 false := ⟨519,by decide⟩
private def p520 : Dom 5 0 false := ⟨520,by decide⟩
private def p525 : Dom 5 0 false := ⟨525,by decide⟩
private def p548 : Dom 5 0 false := ⟨548,by decide⟩
private def p550 : Dom 5 0 false := ⟨550,by decide⟩
private def p561 : Dom 5 0 false := ⟨561,by decide⟩
private def p563 : Dom 5 0 false := ⟨563,by decide⟩
private def p575 : Dom 5 0 false := ⟨575,by decide⟩
private def p584 : Dom 5 0 false := ⟨584,by decide⟩
private def p588 : Dom 5 0 false := ⟨588,by decide⟩
private def p606 : Dom 5 0 false := ⟨606,by decide⟩
private def p651 : Dom 5 0 false := ⟨651,by decide⟩
private def p662 : Dom 5 0 false := ⟨662,by decide⟩
private def p671 : Dom 5 0 false := ⟨671,by decide⟩
private def p674 : Dom 5 0 false := ⟨674,by decide⟩
private def p677 : Dom 5 0 false := ⟨677,by decide⟩
private def p682 : Dom 5 0 false := ⟨682,by decide⟩
private def p685 : Dom 5 0 false := ⟨685,by decide⟩
private def p697 : Dom 5 0 false := ⟨697,by decide⟩
private def p700 : Dom 5 0 false := ⟨700,by decide⟩
private def p711 : Dom 5 0 false := ⟨711,by decide⟩
private def p722 : Dom 5 0 false := ⟨722,by decide⟩
private def p723 : Dom 5 0 false := ⟨723,by decide⟩
private def p724 : Dom 5 0 false := ⟨724,by decide⟩
private def p744 : Dom 5 0 false := ⟨744,by decide⟩
private def p747 : Dom 5 0 false := ⟨747,by decide⟩
private def p756 : Dom 5 0 false := ⟨756,by decide⟩
private def p759 : Dom 5 0 false := ⟨759,by decide⟩
private def p769 : Dom 5 0 false := ⟨769,by decide⟩
private def p770 : Dom 5 0 false := ⟨770,by decide⟩
private def p793 : Dom 5 0 false := ⟨793,by decide⟩
private def p797 : Dom 5 0 false := ⟨797,by decide⟩
private def p798 : Dom 5 0 false := ⟨798,by decide⟩
private def p819 : Dom 5 0 false := ⟨819,by decide⟩
private def p830 : Dom 5 0 false := ⟨830,by decide⟩
private def p850 : Dom 5 0 false := ⟨850,by decide⟩
private def p864 : Dom 5 0 false := ⟨864,by decide⟩
private def p867 : Dom 5 0 false := ⟨867,by decide⟩
private def p874 : Dom 5 0 false := ⟨874,by decide⟩
private def p891 : Dom 5 0 false := ⟨891,by decide⟩
private def p895 : Dom 5 0 false := ⟨895,by decide⟩
private def p896 : Dom 5 0 false := ⟨896,by decide⟩
private def p917 : Dom 5 0 false := ⟨917,by decide⟩
private def p920 : Dom 5 0 false := ⟨920,by decide⟩
private def p922 : Dom 5 0 false := ⟨922,by decide⟩
private def p945 : Dom 5 0 false := ⟨945,by decide⟩
private def p960 : Dom 5 0 false := ⟨960,by decide⟩
private def p978 : Dom 5 0 false := ⟨978,by decide⟩
private def p980 : Dom 5 0 false := ⟨980,by decide⟩
private def p991 : Dom 5 0 false := ⟨991,by decide⟩
private def p1001 : Dom 5 0 false := ⟨1001,by decide⟩
private def p1009 : Dom 5 0 false := ⟨1009,by decide⟩
private def p1021 : Dom 5 0 false := ⟨1021,by decide⟩
private def p1022 : Dom 5 0 false := ⟨1022,by decide⟩
private def blocks : List (Block (Dom 5 0 false)) := [
  [(p88,p123),(p519,p548)],
  [(p520,p711),(p797,p978)],
  [(p120,p430),(p744,p830)],
  [(p116,p313),(p700,p1009)],
  [(p227,p397),(p525,p867)],
  [(p30,p44),(p671,p685)],
  [(p209,p418),(p747,p920)],
  [(p340,p439),(p561,p722)],
  [(p21,p22),(p1021,p1022)],
  [(p401,p508),(p697,p724)],
  [(p365,p455),(p606,p756)],
  [(p651,p674),(p850,p891)],
  [(p60,p176),(p793,p917)],
  [(p58,p495),(p513,p980)],
  [(p145,p308),(p575,p922)],
  [(p662,p759),(p769,p864)],
  [(p27,p77),(p416,p502)],
  [(p124,p485),(p682,p819)],
  [(p181,p483),(p584,p798)],
  [(p550,p677),(p874,p1001)],
  [(p139,p199),(p259,p335)],
  [(p25,p490),(p563,p960)],
  [(p256,p511),(p895,p896)],
  [(p277,p378),(p700,p723)],
  [(p85,p238),(p588,p759)],
  [(p17,p162),(p770,p945)],
  [(p124,p331),(p744,p991)]]
theorem hard : HardOne (@project 5 0 false) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B500_5
namespace B500_10
private def p3 : Dom 5 0 false := ⟨3,by decide⟩
private def p8 : Dom 5 0 false := ⟨8,by decide⟩
private def p9 : Dom 5 0 false := ⟨9,by decide⟩
private def p17 : Dom 5 0 false := ⟨17,by decide⟩
private def p24 : Dom 5 0 false := ⟨24,by decide⟩
private def p30 : Dom 5 0 false := ⟨30,by decide⟩
private def p62 : Dom 5 0 false := ⟨62,by decide⟩
private def p68 : Dom 5 0 false := ⟨68,by decide⟩
private def p84 : Dom 5 0 false := ⟨84,by decide⟩
private def p89 : Dom 5 0 false := ⟨89,by decide⟩
private def p112 : Dom 5 0 false := ⟨112,by decide⟩
private def p123 : Dom 5 0 false := ⟨123,by decide⟩
private def p127 : Dom 5 0 false := ⟨127,by decide⟩
private def p129 : Dom 5 0 false := ⟨129,by decide⟩
private def p136 : Dom 5 0 false := ⟨136,by decide⟩
private def p145 : Dom 5 0 false := ⟨145,by decide⟩
private def p167 : Dom 5 0 false := ⟨167,by decide⟩
private def p168 : Dom 5 0 false := ⟨168,by decide⟩
private def p186 : Dom 5 0 false := ⟨186,by decide⟩
private def p192 : Dom 5 0 false := ⟨192,by decide⟩
private def p193 : Dom 5 0 false := ⟨193,by decide⟩
private def p208 : Dom 5 0 false := ⟨208,by decide⟩
private def p216 : Dom 5 0 false := ⟨216,by decide⟩
private def p229 : Dom 5 0 false := ⟨229,by decide⟩
private def p237 : Dom 5 0 false := ⟨237,by decide⟩
private def p240 : Dom 5 0 false := ⟨240,by decide⟩
private def p246 : Dom 5 0 false := ⟨246,by decide⟩
private def p251 : Dom 5 0 false := ⟨251,by decide⟩
private def p260 : Dom 5 0 false := ⟨260,by decide⟩
private def p262 : Dom 5 0 false := ⟨262,by decide⟩
private def p274 : Dom 5 0 false := ⟨274,by decide⟩
private def p277 : Dom 5 0 false := ⟨277,by decide⟩
private def p279 : Dom 5 0 false := ⟨279,by decide⟩
private def p290 : Dom 5 0 false := ⟨290,by decide⟩
private def p325 : Dom 5 0 false := ⟨325,by decide⟩
private def p331 : Dom 5 0 false := ⟨331,by decide⟩
private def p334 : Dom 5 0 false := ⟨334,by decide⟩
private def p340 : Dom 5 0 false := ⟨340,by decide⟩
private def p341 : Dom 5 0 false := ⟨341,by decide⟩
private def p355 : Dom 5 0 false := ⟨355,by decide⟩
private def p375 : Dom 5 0 false := ⟨375,by decide⟩
private def p382 : Dom 5 0 false := ⟨382,by decide⟩
private def p397 : Dom 5 0 false := ⟨397,by decide⟩
private def p400 : Dom 5 0 false := ⟨400,by decide⟩
private def p416 : Dom 5 0 false := ⟨416,by decide⟩
private def p427 : Dom 5 0 false := ⟨427,by decide⟩
private def p428 : Dom 5 0 false := ⟨428,by decide⟩
private def p443 : Dom 5 0 false := ⟨443,by decide⟩
private def p448 : Dom 5 0 false := ⟨448,by decide⟩
private def p460 : Dom 5 0 false := ⟨460,by decide⟩
private def p461 : Dom 5 0 false := ⟨461,by decide⟩
private def p490 : Dom 5 0 false := ⟨490,by decide⟩
private def p495 : Dom 5 0 false := ⟨495,by decide⟩
private def p508 : Dom 5 0 false := ⟨508,by decide⟩
private def p515 : Dom 5 0 false := ⟨515,by decide⟩
private def p519 : Dom 5 0 false := ⟨519,by decide⟩
private def p520 : Dom 5 0 false := ⟨520,by decide⟩
private def p548 : Dom 5 0 false := ⟨548,by decide⟩
private def p552 : Dom 5 0 false := ⟨552,by decide⟩
private def p567 : Dom 5 0 false := ⟨567,by decide⟩
private def p580 : Dom 5 0 false := ⟨580,by decide⟩
private def p581 : Dom 5 0 false := ⟨581,by decide⟩
private def p594 : Dom 5 0 false := ⟨594,by decide⟩
private def p650 : Dom 5 0 false := ⟨650,by decide⟩
private def p682 : Dom 5 0 false := ⟨682,by decide⟩
private def p700 : Dom 5 0 false := ⟨700,by decide⟩
private def p705 : Dom 5 0 false := ⟨705,by decide⟩
private def p710 : Dom 5 0 false := ⟨710,by decide⟩
private def p713 : Dom 5 0 false := ⟨713,by decide⟩
private def p731 : Dom 5 0 false := ⟨731,by decide⟩
private def p749 : Dom 5 0 false := ⟨749,by decide⟩
private def p754 : Dom 5 0 false := ⟨754,by decide⟩
private def p764 : Dom 5 0 false := ⟨764,by decide⟩
private def p767 : Dom 5 0 false := ⟨767,by decide⟩
private def p768 : Dom 5 0 false := ⟨768,by decide⟩
private def p796 : Dom 5 0 false := ⟨796,by decide⟩
private def p799 : Dom 5 0 false := ⟨799,by decide⟩
private def p802 : Dom 5 0 false := ⟨802,by decide⟩
private def p809 : Dom 5 0 false := ⟨809,by decide⟩
private def p813 : Dom 5 0 false := ⟨813,by decide⟩
private def p837 : Dom 5 0 false := ⟨837,by decide⟩
private def p846 : Dom 5 0 false := ⟨846,by decide⟩
private def p851 : Dom 5 0 false := ⟨851,by decide⟩
private def p874 : Dom 5 0 false := ⟨874,by decide⟩
private def p888 : Dom 5 0 false := ⟨888,by decide⟩
private def p910 : Dom 5 0 false := ⟨910,by decide⟩
private def p930 : Dom 5 0 false := ⟨930,by decide⟩
private def p933 : Dom 5 0 false := ⟨933,by decide⟩
private def p948 : Dom 5 0 false := ⟨948,by decide⟩
private def p950 : Dom 5 0 false := ⟨950,by decide⟩
private def p952 : Dom 5 0 false := ⟨952,by decide⟩
private def p957 : Dom 5 0 false := ⟨957,by decide⟩
private def p967 : Dom 5 0 false := ⟨967,by decide⟩
private def p972 : Dom 5 0 false := ⟨972,by decide⟩
private def p980 : Dom 5 0 false := ⟨980,by decide⟩
private def p984 : Dom 5 0 false := ⟨984,by decide⟩
private def p985 : Dom 5 0 false := ⟨985,by decide⟩
private def p992 : Dom 5 0 false := ⟨992,by decide⟩
private def p997 : Dom 5 0 false := ⟨997,by decide⟩
private def p1002 : Dom 5 0 false := ⟨1002,by decide⟩
private def p1004 : Dom 5 0 false := ⟨1004,by decide⟩
private def p1012 : Dom 5 0 false := ⟨1012,by decide⟩
private def blocks : List (Block (Dom 5 0 false)) := [
  [(p68,p427),(p710,p809)],
  [(p186,p192),(p552,p594)],
  [(p62,p129),(p260,p443)],
  [(p84,p237),(p851,p1002)],
  [(p240,p416),(p700,p1004)],
  [(p89,p251),(p520,p682)],
  [(p3,p334),(p650,p967)],
  [(p274,p382),(p400,p508)],
  [(p167,p341),(p749,p799)],
  [(p837,p846),(p950,p957)],
  [(p127,p490),(p567,p930)],
  [(p193,p325),(p764,p888)],
  [(p9,p461),(p548,p992)],
  [(p123,p340),(p581,p874)],
  [(p112,p168),(p768,p984)],
  [(p375,p460),(p580,p767)],
  [(p290,p331),(p933,p972)],
  [(p8,p145),(p813,p948)],
  [(p24,p208),(p796,p980)],
  [(p84,p495),(p515,p952)],
  [(p229,p246),(p262,p277)],
  [(p216,p397),(p731,p910)],
  [(p136,p428),(p705,p997)],
  [(p30,p448),(p519,p985)],
  [(p17,p279),(p754,p1012)],
  [(p136,p355),(p713,p802)]]
theorem hard : HardOne (@project 5 0 false) (query 10) := by
  apply check_hard _ _ blocks <;> decide
end B500_10
end C03FiveFormal
