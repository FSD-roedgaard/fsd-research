import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B400_3
private def p1 : Dom 4 0 false := ⟨1,by decide⟩
private def p7 : Dom 4 0 false := ⟨7,by decide⟩
private def p13 : Dom 4 0 false := ⟨13,by decide⟩
private def p14 : Dom 4 0 false := ⟨14,by decide⟩
private def p25 : Dom 4 0 false := ⟨25,by decide⟩
private def p50 : Dom 4 0 false := ⟨50,by decide⟩
private def p72 : Dom 4 0 false := ⟨72,by decide⟩
private def p85 : Dom 4 0 false := ⟨85,by decide⟩
private def p92 : Dom 4 0 false := ⟨92,by decide⟩
private def p107 : Dom 4 0 false := ⟨107,by decide⟩
private def p112 : Dom 4 0 false := ⟨112,by decide⟩
private def p123 : Dom 4 0 false := ⟨123,by decide⟩
private def p128 : Dom 4 0 false := ⟨128,by decide⟩
private def p137 : Dom 4 0 false := ⟨137,by decide⟩
private def p144 : Dom 4 0 false := ⟨144,by decide⟩
private def p147 : Dom 4 0 false := ⟨147,by decide⟩
private def p153 : Dom 4 0 false := ⟨153,by decide⟩
private def p154 : Dom 4 0 false := ⟨154,by decide⟩
private def p160 : Dom 4 0 false := ⟨160,by decide⟩
private def p175 : Dom 4 0 false := ⟨175,by decide⟩
private def p181 : Dom 4 0 false := ⟨181,by decide⟩
private def p191 : Dom 4 0 false := ⟨191,by decide⟩
private def p201 : Dom 4 0 false := ⟨201,by decide⟩
private def p208 : Dom 4 0 false := ⟨208,by decide⟩
private def p214 : Dom 4 0 false := ⟨214,by decide⟩
private def p243 : Dom 4 0 false := ⟨243,by decide⟩
private def p256 : Dom 4 0 false := ⟨256,by decide⟩
private def p257 : Dom 4 0 false := ⟨257,by decide⟩
private def p259 : Dom 4 0 false := ⟨259,by decide⟩
private def p262 : Dom 4 0 false := ⟨262,by decide⟩
private def p276 : Dom 4 0 false := ⟨276,by decide⟩
private def p288 : Dom 4 0 false := ⟨288,by decide⟩
private def p297 : Dom 4 0 false := ⟨297,by decide⟩
private def p324 : Dom 4 0 false := ⟨324,by decide⟩
private def p340 : Dom 4 0 false := ⟨340,by decide⟩
private def p355 : Dom 4 0 false := ⟨355,by decide⟩
private def p371 : Dom 4 0 false := ⟨371,by decide⟩
private def p377 : Dom 4 0 false := ⟨377,by decide⟩
private def p378 : Dom 4 0 false := ⟨378,by decide⟩
private def p385 : Dom 4 0 false := ⟨385,by decide⟩
private def p387 : Dom 4 0 false := ⟨387,by decide⟩
private def p401 : Dom 4 0 false := ⟨401,by decide⟩
private def p432 : Dom 4 0 false := ⟨432,by decide⟩
private def p437 : Dom 4 0 false := ⟨437,by decide⟩
private def p439 : Dom 4 0 false := ⟨439,by decide⟩
private def p441 : Dom 4 0 false := ⟨441,by decide⟩
private def p458 : Dom 4 0 false := ⟨458,by decide⟩
private def p486 : Dom 4 0 false := ⟨486,by decide⟩
private def p495 : Dom 4 0 false := ⟨495,by decide⟩
private def p505 : Dom 4 0 false := ⟨505,by decide⟩
private def p515 : Dom 4 0 false := ⟨515,by decide⟩
private def p517 : Dom 4 0 false := ⟨517,by decide⟩
private def p518 : Dom 4 0 false := ⟨518,by decide⟩
private def p523 : Dom 4 0 false := ⟨523,by decide⟩
private def p524 : Dom 4 0 false := ⟨524,by decide⟩
private def p544 : Dom 4 0 false := ⟨544,by decide⟩
private def p556 : Dom 4 0 false := ⟨556,by decide⟩
private def p558 : Dom 4 0 false := ⟨558,by decide⟩
private def p580 : Dom 4 0 false := ⟨580,by decide⟩
private def p589 : Dom 4 0 false := ⟨589,by decide⟩
private def p601 : Dom 4 0 false := ⟨601,by decide⟩
private def p616 : Dom 4 0 false := ⟨616,by decide⟩
private def p641 : Dom 4 0 false := ⟨641,by decide⟩
private def p643 : Dom 4 0 false := ⟨643,by decide⟩
private def p658 : Dom 4 0 false := ⟨658,by decide⟩
private def p659 : Dom 4 0 false := ⟨659,by decide⟩
private def p664 : Dom 4 0 false := ⟨664,by decide⟩
private def p667 : Dom 4 0 false := ⟨667,by decide⟩
private def p672 : Dom 4 0 false := ⟨672,by decide⟩
private def p685 : Dom 4 0 false := ⟨685,by decide⟩
private def p695 : Dom 4 0 false := ⟨695,by decide⟩
private def p701 : Dom 4 0 false := ⟨701,by decide⟩
private def p710 : Dom 4 0 false := ⟨710,by decide⟩
private def p718 : Dom 4 0 false := ⟨718,by decide⟩
private def p721 : Dom 4 0 false := ⟨721,by decide⟩
private def p741 : Dom 4 0 false := ⟨741,by decide⟩
private def p749 : Dom 4 0 false := ⟨749,by decide⟩
private def p760 : Dom 4 0 false := ⟨760,by decide⟩
private def p772 : Dom 4 0 false := ⟨772,by decide⟩
private def p775 : Dom 4 0 false := ⟨775,by decide⟩
private def p788 : Dom 4 0 false := ⟨788,by decide⟩
private def p791 : Dom 4 0 false := ⟨791,by decide⟩
private def p818 : Dom 4 0 false := ⟨818,by decide⟩
private def p827 : Dom 4 0 false := ⟨827,by decide⟩
private def p832 : Dom 4 0 false := ⟨832,by decide⟩
private def p847 : Dom 4 0 false := ⟨847,by decide⟩
private def p853 : Dom 4 0 false := ⟨853,by decide⟩
private def p863 : Dom 4 0 false := ⟨863,by decide⟩
private def p877 : Dom 4 0 false := ⟨877,by decide⟩
private def p883 : Dom 4 0 false := ⟨883,by decide⟩
private def p890 : Dom 4 0 false := ⟨890,by decide⟩
private def p894 : Dom 4 0 false := ⟨894,by decide⟩
private def p898 : Dom 4 0 false := ⟨898,by decide⟩
private def p911 : Dom 4 0 false := ⟨911,by decide⟩
private def p946 : Dom 4 0 false := ⟨946,by decide⟩
private def p956 : Dom 4 0 false := ⟨956,by decide⟩
private def p960 : Dom 4 0 false := ⟨960,by decide⟩
private def p977 : Dom 4 0 false := ⟨977,by decide⟩
private def p982 : Dom 4 0 false := ⟨982,by decide⟩
private def p986 : Dom 4 0 false := ⟨986,by decide⟩
private def p987 : Dom 4 0 false := ⟨987,by decide⟩
private def p992 : Dom 4 0 false := ⟨992,by decide⟩
private def p995 : Dom 4 0 false := ⟨995,by decide⟩
private def p998 : Dom 4 0 false := ⟨998,by decide⟩
private def p1002 : Dom 4 0 false := ⟨1002,by decide⟩
private def p1017 : Dom 4 0 false := ⟨1017,by decide⟩
private def blocks : List (Block (Dom 4 0 false)) := [
  [(p92,p181),(p262,p495)],
  [(p144,p153),(p883,p890)],
  [(p85,p112),(p214,p243)],
  [(p580,p616),(p791,p827)],
  [(p14,p486),(p695,p863)],
  [(p589,p658),(p772,p987)],
  [(p128,p439),(p517,p818)],
  [(p340,p401),(p544,p741)],
  [(p147,p297),(p518,p956)],
  [(p288,p385),(p524,p685)],
  [(p7,p154),(p894,p995)],
  [(p1,p458),(p523,p960)],
  [(p517,p667),(p847,p977)],
  [(p641,p760),(p788,p877)],
  [(p107,p378),(p659,p898)],
  [(p276,p387),(p601,p718)],
  [(p72,p160),(p558,p710)],
  [(p25,p505),(p672,p832)],
  [(p257,p441),(p544,p664)],
  [(p13,p123),(p191,p201)],
  [(p324,p377),(p911,p946)],
  [(p175,p355),(p556,p992)],
  [(p137,p371),(p515,p1017)],
  [(p721,p749),(p982,p1002)],
  [(p259,p432),(p853,p998)],
  [(p13,p208),(p775,p986)],
  [(p1,p256),(p701,p956)],
  [(p50,p437),(p643,p772)]]
theorem hard : HardOne (@project 4 0 false) (query 3) := by
  apply check_hard _ _ blocks <;> decide
end B400_3
namespace B400_21
private def p2 : Dom 4 0 false := ⟨2,by decide⟩
private def p11 : Dom 4 0 false := ⟨11,by decide⟩
private def p16 : Dom 4 0 false := ⟨16,by decide⟩
private def p20 : Dom 4 0 false := ⟨20,by decide⟩
private def p42 : Dom 4 0 false := ⟨42,by decide⟩
private def p48 : Dom 4 0 false := ⟨48,by decide⟩
private def p65 : Dom 4 0 false := ⟨65,by decide⟩
private def p80 : Dom 4 0 false := ⟨80,by decide⟩
private def p92 : Dom 4 0 false := ⟨92,by decide⟩
private def p99 : Dom 4 0 false := ⟨99,by decide⟩
private def p100 : Dom 4 0 false := ⟨100,by decide⟩
private def p111 : Dom 4 0 false := ⟨111,by decide⟩
private def p112 : Dom 4 0 false := ⟨112,by decide⟩
private def p116 : Dom 4 0 false := ⟨116,by decide⟩
private def p128 : Dom 4 0 false := ⟨128,by decide⟩
private def p137 : Dom 4 0 false := ⟨137,by decide⟩
private def p146 : Dom 4 0 false := ⟨146,by decide⟩
private def p193 : Dom 4 0 false := ⟨193,by decide⟩
private def p214 : Dom 4 0 false := ⟨214,by decide⟩
private def p215 : Dom 4 0 false := ⟨215,by decide⟩
private def p222 : Dom 4 0 false := ⟨222,by decide⟩
private def p224 : Dom 4 0 false := ⟨224,by decide⟩
private def p251 : Dom 4 0 false := ⟨251,by decide⟩
private def p254 : Dom 4 0 false := ⟨254,by decide⟩
private def p256 : Dom 4 0 false := ⟨256,by decide⟩
private def p259 : Dom 4 0 false := ⟨259,by decide⟩
private def p260 : Dom 4 0 false := ⟨260,by decide⟩
private def p274 : Dom 4 0 false := ⟨274,by decide⟩
private def p276 : Dom 4 0 false := ⟨276,by decide⟩
private def p279 : Dom 4 0 false := ⟨279,by decide⟩
private def p301 : Dom 4 0 false := ⟨301,by decide⟩
private def p306 : Dom 4 0 false := ⟨306,by decide⟩
private def p310 : Dom 4 0 false := ⟨310,by decide⟩
private def p320 : Dom 4 0 false := ⟨320,by decide⟩
private def p352 : Dom 4 0 false := ⟨352,by decide⟩
private def p366 : Dom 4 0 false := ⟨366,by decide⟩
private def p386 : Dom 4 0 false := ⟨386,by decide⟩
private def p399 : Dom 4 0 false := ⟨399,by decide⟩
private def p401 : Dom 4 0 false := ⟨401,by decide⟩
private def p402 : Dom 4 0 false := ⟨402,by decide⟩
private def p413 : Dom 4 0 false := ⟨413,by decide⟩
private def p418 : Dom 4 0 false := ⟨418,by decide⟩
private def p421 : Dom 4 0 false := ⟨421,by decide⟩
private def p423 : Dom 4 0 false := ⟨423,by decide⟩
private def p449 : Dom 4 0 false := ⟨449,by decide⟩
private def p455 : Dom 4 0 false := ⟨455,by decide⟩
private def p458 : Dom 4 0 false := ⟨458,by decide⟩
private def p476 : Dom 4 0 false := ⟨476,by decide⟩
private def p477 : Dom 4 0 false := ⟨477,by decide⟩
private def p495 : Dom 4 0 false := ⟨495,by decide⟩
private def p508 : Dom 4 0 false := ⟨508,by decide⟩
private def p515 : Dom 4 0 false := ⟨515,by decide⟩
private def p517 : Dom 4 0 false := ⟨517,by decide⟩
private def p521 : Dom 4 0 false := ⟨521,by decide⟩
private def p523 : Dom 4 0 false := ⟨523,by decide⟩
private def p532 : Dom 4 0 false := ⟨532,by decide⟩
private def p536 : Dom 4 0 false := ⟨536,by decide⟩
private def p540 : Dom 4 0 false := ⟨540,by decide⟩
private def p554 : Dom 4 0 false := ⟨554,by decide⟩
private def p564 : Dom 4 0 false := ⟨564,by decide⟩
private def p593 : Dom 4 0 false := ⟨593,by decide⟩
private def p604 : Dom 4 0 false := ⟨604,by decide⟩
private def p611 : Dom 4 0 false := ⟨611,by decide⟩
private def p623 : Dom 4 0 false := ⟨623,by decide⟩
private def p624 : Dom 4 0 false := ⟨624,by decide⟩
private def p649 : Dom 4 0 false := ⟨649,by decide⟩
private def p650 : Dom 4 0 false := ⟨650,by decide⟩
private def p657 : Dom 4 0 false := ⟨657,by decide⟩
private def p658 : Dom 4 0 false := ⟨658,by decide⟩
private def p677 : Dom 4 0 false := ⟨677,by decide⟩
private def p703 : Dom 4 0 false := ⟨703,by decide⟩
private def p718 : Dom 4 0 false := ⟨718,by decide⟩
private def p726 : Dom 4 0 false := ⟨726,by decide⟩
private def p727 : Dom 4 0 false := ⟨727,by decide⟩
private def p728 : Dom 4 0 false := ⟨728,by decide⟩
private def p734 : Dom 4 0 false := ⟨734,by decide⟩
private def p744 : Dom 4 0 false := ⟨744,by decide⟩
private def p749 : Dom 4 0 false := ⟨749,by decide⟩
private def p758 : Dom 4 0 false := ⟨758,by decide⟩
private def p766 : Dom 4 0 false := ⟨766,by decide⟩
private def p790 : Dom 4 0 false := ⟨790,by decide⟩
private def p800 : Dom 4 0 false := ⟨800,by decide⟩
private def p804 : Dom 4 0 false := ⟨804,by decide⟩
private def p811 : Dom 4 0 false := ⟨811,by decide⟩
private def p820 : Dom 4 0 false := ⟨820,by decide⟩
private def p858 : Dom 4 0 false := ⟨858,by decide⟩
private def p868 : Dom 4 0 false := ⟨868,by decide⟩
private def p877 : Dom 4 0 false := ⟨877,by decide⟩
private def p887 : Dom 4 0 false := ⟨887,by decide⟩
private def p893 : Dom 4 0 false := ⟨893,by decide⟩
private def p898 : Dom 4 0 false := ⟨898,by decide⟩
private def p899 : Dom 4 0 false := ⟨899,by decide⟩
private def p935 : Dom 4 0 false := ⟨935,by decide⟩
private def p939 : Dom 4 0 false := ⟨939,by decide⟩
private def p942 : Dom 4 0 false := ⟨942,by decide⟩
private def p949 : Dom 4 0 false := ⟨949,by decide⟩
private def p967 : Dom 4 0 false := ⟨967,by decide⟩
private def p971 : Dom 4 0 false := ⟨971,by decide⟩
private def p973 : Dom 4 0 false := ⟨973,by decide⟩
private def p1008 : Dom 4 0 false := ⟨1008,by decide⟩
private def p1014 : Dom 4 0 false := ⟨1014,by decide⟩
private def p1017 : Dom 4 0 false := ⟨1017,by decide⟩
private def p1020 : Dom 4 0 false := ⟨1020,by decide⟩
private def p1023 : Dom 4 0 false := ⟨1023,by decide⟩
private def blocks : List (Block (Dom 4 0 false)) := [
  [(p251,p476),(p649,p942)],
  [(p564,p744),(p800,p1020)],
  [(p112,p310),(p703,p1017)],
  [(p16,p254),(p515,p749)],
  [(p11,p401),(p593,p971)],
  [(p116,p215),(p260,p423)],
  [(p352,p455),(p804,p899)],
  [(p214,p418),(p758,p898)],
  [(p256,p399),(p554,p677)],
  [(p20,p111),(p790,p877)],
  [(p532,p536),(p935,p939)],
  [(p99,p222),(p611,p734)],
  [(p2,p137),(p604,p727)],
  [(p80,p193),(p623,p766)],
  [(p128,p508),(p523,p887)],
  [(p146,p386),(p677,p949)],
  [(p42,p224),(p540,p726)],
  [(p279,p320),(p413,p458)],
  [(p301,p449),(p811,p967)],
  [(p657,p728),(p820,p893)],
  [(p65,p274),(p521,p858)],
  [(p92,p476),(p624,p1008)],
  [(p48,p276),(p650,p942)],
  [(p366,p421),(p517,p718)],
  [(p259,p306),(p967,p1014)],
  [(p100,p402),(p658,p868)],
  [(p477,p495),(p973,p1023)]]
theorem hard : HardOne (@project 4 0 false) (query 21) := by
  apply check_hard _ _ blocks <;> decide
end B400_21
end C03FiveFormal
