import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B501_3
private def p37 : Dom 5 0 true := ⟨37,by decide⟩
private def p59 : Dom 5 0 true := ⟨59,by decide⟩
private def p63 : Dom 5 0 true := ⟨63,by decide⟩
private def p70 : Dom 5 0 true := ⟨70,by decide⟩
private def p82 : Dom 5 0 true := ⟨82,by decide⟩
private def p86 : Dom 5 0 true := ⟨86,by decide⟩
private def p87 : Dom 5 0 true := ⟨87,by decide⟩
private def p90 : Dom 5 0 true := ⟨90,by decide⟩
private def p109 : Dom 5 0 true := ⟨109,by decide⟩
private def p114 : Dom 5 0 true := ⟨114,by decide⟩
private def p122 : Dom 5 0 true := ⟨122,by decide⟩
private def p125 : Dom 5 0 true := ⟨125,by decide⟩
private def p126 : Dom 5 0 true := ⟨126,by decide⟩
private def p135 : Dom 5 0 true := ⟨135,by decide⟩
private def p163 : Dom 5 0 true := ⟨163,by decide⟩
private def p179 : Dom 5 0 true := ⟨179,by decide⟩
private def p180 : Dom 5 0 true := ⟨180,by decide⟩
private def p190 : Dom 5 0 true := ⟨190,by decide⟩
private def p203 : Dom 5 0 true := ⟨203,by decide⟩
private def p205 : Dom 5 0 true := ⟨205,by decide⟩
private def p220 : Dom 5 0 true := ⟨220,by decide⟩
private def p221 : Dom 5 0 true := ⟨221,by decide⟩
private def p244 : Dom 5 0 true := ⟨244,by decide⟩
private def p267 : Dom 5 0 true := ⟨267,by decide⟩
private def p269 : Dom 5 0 true := ⟨269,by decide⟩
private def p282 : Dom 5 0 true := ⟨282,by decide⟩
private def p298 : Dom 5 0 true := ⟨298,by decide⟩
private def p312 : Dom 5 0 true := ⟨312,by decide⟩
private def p318 : Dom 5 0 true := ⟨318,by decide⟩
private def p328 : Dom 5 0 true := ⟨328,by decide⟩
private def p329 : Dom 5 0 true := ⟨329,by decide⟩
private def p332 : Dom 5 0 true := ⟨332,by decide⟩
private def p338 : Dom 5 0 true := ⟨338,by decide⟩
private def p348 : Dom 5 0 true := ⟨348,by decide⟩
private def p349 : Dom 5 0 true := ⟨349,by decide⟩
private def p367 : Dom 5 0 true := ⟨367,by decide⟩
private def p370 : Dom 5 0 true := ⟨370,by decide⟩
private def p373 : Dom 5 0 true := ⟨373,by decide⟩
private def p390 : Dom 5 0 true := ⟨390,by decide⟩
private def p395 : Dom 5 0 true := ⟨395,by decide⟩
private def p405 : Dom 5 0 true := ⟨405,by decide⟩
private def p407 : Dom 5 0 true := ⟨407,by decide⟩
private def p422 : Dom 5 0 true := ⟨422,by decide⟩
private def p424 : Dom 5 0 true := ⟨424,by decide⟩
private def p440 : Dom 5 0 true := ⟨440,by decide⟩
private def p457 : Dom 5 0 true := ⟨457,by decide⟩
private def p494 : Dom 5 0 true := ⟨494,by decide⟩
private def p497 : Dom 5 0 true := ⟨497,by decide⟩
private def p500 : Dom 5 0 true := ⟨500,by decide⟩
private def p503 : Dom 5 0 true := ⟨503,by decide⟩
private def p533 : Dom 5 0 true := ⟨533,by decide⟩
private def p534 : Dom 5 0 true := ⟨534,by decide⟩
private def p536 : Dom 5 0 true := ⟨536,by decide⟩
private def p537 : Dom 5 0 true := ⟨537,by decide⟩
private def p549 : Dom 5 0 true := ⟨549,by decide⟩
private def p564 : Dom 5 0 true := ⟨564,by decide⟩
private def p570 : Dom 5 0 true := ⟨570,by decide⟩
private def p572 : Dom 5 0 true := ⟨572,by decide⟩
private def p582 : Dom 5 0 true := ⟨582,by decide⟩
private def p587 : Dom 5 0 true := ⟨587,by decide⟩
private def p590 : Dom 5 0 true := ⟨590,by decide⟩
private def p593 : Dom 5 0 true := ⟨593,by decide⟩
private def p601 : Dom 5 0 true := ⟨601,by decide⟩
private def p613 : Dom 5 0 true := ⟨613,by decide⟩
private def p618 : Dom 5 0 true := ⟨618,by decide⟩
private def p644 : Dom 5 0 true := ⟨644,by decide⟩
private def p666 : Dom 5 0 true := ⟨666,by decide⟩
private def p683 : Dom 5 0 true := ⟨683,by decide⟩
private def p684 : Dom 5 0 true := ⟨684,by decide⟩
private def p698 : Dom 5 0 true := ⟨698,by decide⟩
private def p708 : Dom 5 0 true := ⟨708,by decide⟩
private def p729 : Dom 5 0 true := ⟨729,by decide⟩
private def p735 : Dom 5 0 true := ⟨735,by decide⟩
private def p738 : Dom 5 0 true := ⟨738,by decide⟩
private def p758 : Dom 5 0 true := ⟨758,by decide⟩
private def p765 : Dom 5 0 true := ⟨765,by decide⟩
private def p776 : Dom 5 0 true := ⟨776,by decide⟩
private def p782 : Dom 5 0 true := ⟨782,by decide⟩
private def p801 : Dom 5 0 true := ⟨801,by decide⟩
private def p807 : Dom 5 0 true := ⟨807,by decide⟩
private def p808 : Dom 5 0 true := ⟨808,by decide⟩
private def p810 : Dom 5 0 true := ⟨810,by decide⟩
private def p827 : Dom 5 0 true := ⟨827,by decide⟩
private def p835 : Dom 5 0 true := ⟨835,by decide⟩
private def p841 : Dom 5 0 true := ⟨841,by decide⟩
private def p845 : Dom 5 0 true := ⟨845,by decide⟩
private def p853 : Dom 5 0 true := ⟨853,by decide⟩
private def p858 : Dom 5 0 true := ⟨858,by decide⟩
private def p863 : Dom 5 0 true := ⟨863,by decide⟩
private def p872 : Dom 5 0 true := ⟨872,by decide⟩
private def p875 : Dom 5 0 true := ⟨875,by decide⟩
private def p879 : Dom 5 0 true := ⟨879,by decide⟩
private def p889 : Dom 5 0 true := ⟨889,by decide⟩
private def p890 : Dom 5 0 true := ⟨890,by decide⟩
private def p893 : Dom 5 0 true := ⟨893,by decide⟩
private def p926 : Dom 5 0 true := ⟨926,by decide⟩
private def p927 : Dom 5 0 true := ⟨927,by decide⟩
private def p951 : Dom 5 0 true := ⟨951,by decide⟩
private def p955 : Dom 5 0 true := ⟨955,by decide⟩
private def p962 : Dom 5 0 true := ⟨962,by decide⟩
private def p964 : Dom 5 0 true := ⟨964,by decide⟩
private def p968 : Dom 5 0 true := ⟨968,by decide⟩
private def p969 : Dom 5 0 true := ⟨969,by decide⟩
private def p1013 : Dom 5 0 true := ⟨1013,by decide⟩
private def p1017 : Dom 5 0 true := ⟨1017,by decide⟩
private def blocks : List (Block (Dom 5 0 true)) := [
  [(p90,p395),(p536,p969)],
  [(p63,p269),(p601,p875)],
  [(p318,p332),(p572,p590)],
  [(p618,p644),(p810,p964)],
  [(p126,p180),(p853,p927)],
  [(p533,p684),(p782,p951)],
  [(p729,p735),(p801,p807)],
  [(p298,p457),(p893,p926)],
  [(p564,p758),(p889,p955)],
  [(p109,p203),(p338,p500)],
  [(p37,p220),(p827,p962)],
  [(p424,p503),(p570,p613)],
  [(p135,p370),(p666,p879)],
  [(p312,p367),(p776,p863)],
  [(p82,p163),(p587,p698)],
  [(p87,p179),(p537,p765)],
  [(p267,p349),(p440,p494)],
  [(p390,p407),(p683,p698)],
  [(p405,p422),(p534,p549)],
  [(p205,p497),(p582,p890)],
  [(p282,p328),(p808,p890)],
  [(p70,p122),(p329,p373)],
  [(p59,p190),(p845,p968)],
  [(p708,p738),(p841,p879)],
  [(p114,p221),(p858,p1013)],
  [(p244,p348),(p593,p1017)],
  [(p86,p125),(p835,p872)]]
theorem hard : HardOne (@project 5 0 true) (query 3) := by
  apply check_hard _ _ blocks <;> decide
end B501_3
namespace B501_5
private def p33 : Dom 5 0 true := ⟨33,by decide⟩
private def p41 : Dom 5 0 true := ⟨41,by decide⟩
private def p45 : Dom 5 0 true := ⟨45,by decide⟩
private def p49 : Dom 5 0 true := ⟨49,by decide⟩
private def p51 : Dom 5 0 true := ⟨51,by decide⟩
private def p91 : Dom 5 0 true := ⟨91,by decide⟩
private def p102 : Dom 5 0 true := ⟨102,by decide⟩
private def p110 : Dom 5 0 true := ⟨110,by decide⟩
private def p114 : Dom 5 0 true := ⟨114,by decide⟩
private def p118 : Dom 5 0 true := ⟨118,by decide⟩
private def p122 : Dom 5 0 true := ⟨122,by decide⟩
private def p158 : Dom 5 0 true := ⟨158,by decide⟩
private def p159 : Dom 5 0 true := ⟨159,by decide⟩
private def p163 : Dom 5 0 true := ⟨163,by decide⟩
private def p174 : Dom 5 0 true := ⟨174,by decide⟩
private def p177 : Dom 5 0 true := ⟨177,by decide⟩
private def p182 : Dom 5 0 true := ⟨182,by decide⟩
private def p188 : Dom 5 0 true := ⟨188,by decide⟩
private def p194 : Dom 5 0 true := ⟨194,by decide⟩
private def p197 : Dom 5 0 true := ⟨197,by decide⟩
private def p213 : Dom 5 0 true := ⟨213,by decide⟩
private def p225 : Dom 5 0 true := ⟨225,by decide⟩
private def p231 : Dom 5 0 true := ⟨231,by decide⟩
private def p241 : Dom 5 0 true := ⟨241,by decide⟩
private def p249 : Dom 5 0 true := ⟨249,by decide⟩
private def p252 : Dom 5 0 true := ⟨252,by decide⟩
private def p255 : Dom 5 0 true := ⟨255,by decide⟩
private def p266 : Dom 5 0 true := ⟨266,by decide⟩
private def p269 : Dom 5 0 true := ⟨269,by decide⟩
private def p271 : Dom 5 0 true := ⟨271,by decide⟩
private def p282 : Dom 5 0 true := ⟨282,by decide⟩
private def p283 : Dom 5 0 true := ⟨283,by decide⟩
private def p284 : Dom 5 0 true := ⟨284,by decide⟩
private def p291 : Dom 5 0 true := ⟨291,by decide⟩
private def p305 : Dom 5 0 true := ⟨305,by decide⟩
private def p311 : Dom 5 0 true := ⟨311,by decide⟩
private def p312 : Dom 5 0 true := ⟨312,by decide⟩
private def p339 : Dom 5 0 true := ⟨339,by decide⟩
private def p348 : Dom 5 0 true := ⟨348,by decide⟩
private def p349 : Dom 5 0 true := ⟨349,by decide⟩
private def p390 : Dom 5 0 true := ⟨390,by decide⟩
private def p391 : Dom 5 0 true := ⟨391,by decide⟩
private def p392 : Dom 5 0 true := ⟨392,by decide⟩
private def p393 : Dom 5 0 true := ⟨393,by decide⟩
private def p395 : Dom 5 0 true := ⟨395,by decide⟩
private def p405 : Dom 5 0 true := ⟨405,by decide⟩
private def p424 : Dom 5 0 true := ⟨424,by decide⟩
private def p442 : Dom 5 0 true := ⟨442,by decide⟩
private def p452 : Dom 5 0 true := ⟨452,by decide⟩
private def p472 : Dom 5 0 true := ⟨472,by decide⟩
private def p491 : Dom 5 0 true := ⟨491,by decide⟩
private def p509 : Dom 5 0 true := ⟨509,by decide⟩
private def p528 : Dom 5 0 true := ⟨528,by decide⟩
private def p532 : Dom 5 0 true := ⟨532,by decide⟩
private def p538 : Dom 5 0 true := ⟨538,by decide⟩
private def p541 : Dom 5 0 true := ⟨541,by decide⟩
private def p547 : Dom 5 0 true := ⟨547,by decide⟩
private def p578 : Dom 5 0 true := ⟨578,by decide⟩
private def p583 : Dom 5 0 true := ⟨583,by decide⟩
private def p587 : Dom 5 0 true := ⟨587,by decide⟩
private def p597 : Dom 5 0 true := ⟨597,by decide⟩
private def p601 : Dom 5 0 true := ⟨601,by decide⟩
private def p609 : Dom 5 0 true := ⟨609,by decide⟩
private def p613 : Dom 5 0 true := ⟨613,by decide⟩
private def p639 : Dom 5 0 true := ⟨639,by decide⟩
private def p645 : Dom 5 0 true := ⟨645,by decide⟩
private def p652 : Dom 5 0 true := ⟨652,by decide⟩
private def p686 : Dom 5 0 true := ⟨686,by decide⟩
private def p714 : Dom 5 0 true := ⟨714,by decide⟩
private def p720 : Dom 5 0 true := ⟨720,by decide⟩
private def p726 : Dom 5 0 true := ⟨726,by decide⟩
private def p737 : Dom 5 0 true := ⟨737,by decide⟩
private def p743 : Dom 5 0 true := ⟨743,by decide⟩
private def p748 : Dom 5 0 true := ⟨748,by decide⟩
private def p758 : Dom 5 0 true := ⟨758,by decide⟩
private def p760 : Dom 5 0 true := ⟨760,by decide⟩
private def p778 : Dom 5 0 true := ⟨778,by decide⟩
private def p780 : Dom 5 0 true := ⟨780,by decide⟩
private def p781 : Dom 5 0 true := ⟨781,by decide⟩
private def p807 : Dom 5 0 true := ⟨807,by decide⟩
private def p825 : Dom 5 0 true := ⟨825,by decide⟩
private def p835 : Dom 5 0 true := ⟨835,by decide⟩
private def p838 : Dom 5 0 true := ⟨838,by decide⟩
private def p865 : Dom 5 0 true := ⟨865,by decide⟩
private def p872 : Dom 5 0 true := ⟨872,by decide⟩
private def p893 : Dom 5 0 true := ⟨893,by decide⟩
private def p900 : Dom 5 0 true := ⟨900,by decide⟩
private def p903 : Dom 5 0 true := ⟨903,by decide⟩
private def p907 : Dom 5 0 true := ⟨907,by decide⟩
private def p912 : Dom 5 0 true := ⟨912,by decide⟩
private def p914 : Dom 5 0 true := ⟨914,by decide⟩
private def p929 : Dom 5 0 true := ⟨929,by decide⟩
private def p934 : Dom 5 0 true := ⟨934,by decide⟩
private def p938 : Dom 5 0 true := ⟨938,by decide⟩
private def p944 : Dom 5 0 true := ⟨944,by decide⟩
private def p946 : Dom 5 0 true := ⟨946,by decide⟩
private def p953 : Dom 5 0 true := ⟨953,by decide⟩
private def p962 : Dom 5 0 true := ⟨962,by decide⟩
private def p963 : Dom 5 0 true := ⟨963,by decide⟩
private def p964 : Dom 5 0 true := ⟨964,by decide⟩
private def p968 : Dom 5 0 true := ⟨968,by decide⟩
private def p974 : Dom 5 0 true := ⟨974,by decide⟩
private def p975 : Dom 5 0 true := ⟨975,by decide⟩
private def p1005 : Dom 5 0 true := ⟨1005,by decide⟩
private def p1008 : Dom 5 0 true := ⟨1008,by decide⟩
private def p1011 : Dom 5 0 true := ⟨1011,by decide⟩
private def p1014 : Dom 5 0 true := ⟨1014,by decide⟩
private def p1017 : Dom 5 0 true := ⟨1017,by decide⟩
private def blocks : List (Block (Dom 5 0 true)) := [
  [(p182,p284),(p538,p944)],
  [(p110,p252),(p865,p1011)],
  [(p45,p91),(p953,p975)],
  [(p49,p114),(p391,p452)],
  [(p393,p472),(p825,p872)],
  [(p645,p652),(p1008,p1017)],
  [(p41,p177),(p269,p405)],
  [(p102,p491),(p541,p912)],
  [(p639,p758),(p781,p900)],
  [(p231,p266),(p714,p807)],
  [(p194,p197),(p929,p934)],
  [(p282,p312),(p583,p613)],
  [(p158,p395),(p760,p1005)],
  [(p33,p188),(p587,p726)],
  [(p122,p174),(p348,p392)],
  [(p255,p349),(p609,p963)],
  [(p271,p311),(p914,p938)],
  [(p547,p601),(p946,p968)],
  [(p532,p720),(p778,p974)],
  [(p249,p509),(p578,p838)],
  [(p780,p835),(p907,p964)],
  [(p241,p291),(p597,p903)],
  [(p213,p225),(p962,p1014)],
  [(p339,p424),(p597,p686)],
  [(p159,p163),(p390,p442)],
  [(p51,p283),(p748,p964)],
  [(p118,p283),(p528,p893)],
  [(p305,p311),(p737,p743)]]
theorem hard : HardOne (@project 5 0 true) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B501_5
namespace B501_10
private def p47 : Dom 5 0 true := ⟨47,by decide⟩
private def p61 : Dom 5 0 true := ⟨61,by decide⟩
private def p66 : Dom 5 0 true := ⟨66,by decide⟩
private def p86 : Dom 5 0 true := ⟨86,by decide⟩
private def p105 : Dom 5 0 true := ⟨105,by decide⟩
private def p133 : Dom 5 0 true := ⟨133,by decide⟩
private def p140 : Dom 5 0 true := ⟨140,by decide⟩
private def p143 : Dom 5 0 true := ⟨143,by decide⟩
private def p163 : Dom 5 0 true := ⟨163,by decide⟩
private def p187 : Dom 5 0 true := ⟨187,by decide⟩
private def p203 : Dom 5 0 true := ⟨203,by decide⟩
private def p210 : Dom 5 0 true := ⟨210,by decide⟩
private def p234 : Dom 5 0 true := ⟨234,by decide⟩
private def p255 : Dom 5 0 true := ⟨255,by decide⟩
private def p269 : Dom 5 0 true := ⟨269,by decide⟩
private def p284 : Dom 5 0 true := ⟨284,by decide⟩
private def p285 : Dom 5 0 true := ⟨285,by decide⟩
private def p293 : Dom 5 0 true := ⟨293,by decide⟩
private def p296 : Dom 5 0 true := ⟨296,by decide⟩
private def p300 : Dom 5 0 true := ⟨300,by decide⟩
private def p312 : Dom 5 0 true := ⟨312,by decide⟩
private def p316 : Dom 5 0 true := ⟨316,by decide⟩
private def p323 : Dom 5 0 true := ⟨323,by decide⟩
private def p326 : Dom 5 0 true := ⟨326,by decide⟩
private def p327 : Dom 5 0 true := ⟨327,by decide⟩
private def p328 : Dom 5 0 true := ⟨328,by decide⟩
private def p332 : Dom 5 0 true := ⟨332,by decide⟩
private def p333 : Dom 5 0 true := ⟨333,by decide⟩
private def p349 : Dom 5 0 true := ⟨349,by decide⟩
private def p353 : Dom 5 0 true := ⟨353,by decide⟩
private def p360 : Dom 5 0 true := ⟨360,by decide⟩
private def p364 : Dom 5 0 true := ⟨364,by decide⟩
private def p379 : Dom 5 0 true := ⟨379,by decide⟩
private def p391 : Dom 5 0 true := ⟨391,by decide⟩
private def p393 : Dom 5 0 true := ⟨393,by decide⟩
private def p394 : Dom 5 0 true := ⟨394,by decide⟩
private def p405 : Dom 5 0 true := ⟨405,by decide⟩
private def p407 : Dom 5 0 true := ⟨407,by decide⟩
private def p410 : Dom 5 0 true := ⟨410,by decide⟩
private def p420 : Dom 5 0 true := ⟨420,by decide⟩
private def p426 : Dom 5 0 true := ⟨426,by decide⟩
private def p431 : Dom 5 0 true := ⟨431,by decide⟩
private def p435 : Dom 5 0 true := ⟨435,by decide⟩
private def p442 : Dom 5 0 true := ⟨442,by decide⟩
private def p450 : Dom 5 0 true := ⟨450,by decide⟩
private def p462 : Dom 5 0 true := ⟨462,by decide⟩
private def p463 : Dom 5 0 true := ⟨463,by decide⟩
private def p467 : Dom 5 0 true := ⟨467,by decide⟩
private def p478 : Dom 5 0 true := ⟨478,by decide⟩
private def p479 : Dom 5 0 true := ⟨479,by decide⟩
private def p484 : Dom 5 0 true := ⟨484,by decide⟩
private def p488 : Dom 5 0 true := ⟨488,by decide⟩
private def p491 : Dom 5 0 true := ⟨491,by decide⟩
private def p493 : Dom 5 0 true := ⟨493,by decide⟩
private def p509 : Dom 5 0 true := ⟨509,by decide⟩
private def p540 : Dom 5 0 true := ⟨540,by decide⟩
private def p543 : Dom 5 0 true := ⟨543,by decide⟩
private def p551 : Dom 5 0 true := ⟨551,by decide⟩
private def p560 : Dom 5 0 true := ⟨560,by decide⟩
private def p572 : Dom 5 0 true := ⟨572,by decide⟩
private def p583 : Dom 5 0 true := ⟨583,by decide⟩
private def p592 : Dom 5 0 true := ⟨592,by decide⟩
private def p609 : Dom 5 0 true := ⟨609,by decide⟩
private def p613 : Dom 5 0 true := ⟨613,by decide⟩
private def p622 : Dom 5 0 true := ⟨622,by decide⟩
private def p632 : Dom 5 0 true := ⟨632,by decide⟩
private def p636 : Dom 5 0 true := ⟨636,by decide⟩
private def p659 : Dom 5 0 true := ⟨659,by decide⟩
private def p665 : Dom 5 0 true := ⟨665,by decide⟩
private def p678 : Dom 5 0 true := ⟨678,by decide⟩
private def p683 : Dom 5 0 true := ⟨683,by decide⟩
private def p696 : Dom 5 0 true := ⟨696,by decide⟩
private def p716 : Dom 5 0 true := ⟨716,by decide⟩
private def p717 : Dom 5 0 true := ⟨717,by decide⟩
private def p720 : Dom 5 0 true := ⟨720,by decide⟩
private def p726 : Dom 5 0 true := ⟨726,by decide⟩
private def p746 : Dom 5 0 true := ⟨746,by decide⟩
private def p751 : Dom 5 0 true := ⟨751,by decide⟩
private def p758 : Dom 5 0 true := ⟨758,by decide⟩
private def p765 : Dom 5 0 true := ⟨765,by decide⟩
private def p785 : Dom 5 0 true := ⟨785,by decide⟩
private def p786 : Dom 5 0 true := ⟨786,by decide⟩
private def p805 : Dom 5 0 true := ⟨805,by decide⟩
private def p820 : Dom 5 0 true := ⟨820,by decide⟩
private def p835 : Dom 5 0 true := ⟨835,by decide⟩
private def p838 : Dom 5 0 true := ⟨838,by decide⟩
private def p840 : Dom 5 0 true := ⟨840,by decide⟩
private def p844 : Dom 5 0 true := ⟨844,by decide⟩
private def p845 : Dom 5 0 true := ⟨845,by decide⟩
private def p849 : Dom 5 0 true := ⟨849,by decide⟩
private def p853 : Dom 5 0 true := ⟨853,by decide⟩
private def p875 : Dom 5 0 true := ⟨875,by decide⟩
private def p880 : Dom 5 0 true := ⟨880,by decide⟩
private def p893 : Dom 5 0 true := ⟨893,by decide⟩
private def p903 : Dom 5 0 true := ⟨903,by decide⟩
private def p912 : Dom 5 0 true := ⟨912,by decide⟩
private def p914 : Dom 5 0 true := ⟨914,by decide⟩
private def p951 : Dom 5 0 true := ⟨951,by decide⟩
private def p963 : Dom 5 0 true := ⟨963,by decide⟩
private def p965 : Dom 5 0 true := ⟨965,by decide⟩
private def p975 : Dom 5 0 true := ⟨975,by decide⟩
private def p986 : Dom 5 0 true := ⟨986,by decide⟩
private def p987 : Dom 5 0 true := ⟨987,by decide⟩
private def p994 : Dom 5 0 true := ⟨994,by decide⟩
private def p1003 : Dom 5 0 true := ⟨1003,by decide⟩
private def p1014 : Dom 5 0 true := ⟨1014,by decide⟩
private def p1018 : Dom 5 0 true := ⟨1018,by decide⟩
private def blocks : List (Block (Dom 5 0 true)) := [
  [(p360,p491),(p785,p914)],
  [(p105,p163),(p333,p391)],
  [(p407,p478),(p678,p751)],
  [(p462,p467),(p609,p636)],
  [(p316,p410),(p893,p987)],
  [(p143,p296),(p659,p820)],
  [(p805,p849),(p951,p963)],
  [(p293,p431),(p880,p1018)],
  [(p269,p323),(p696,p758)],
  [(p312,p349),(p903,p994)],
  [(p66,p234),(p332,p484)],
  [(p203,p328),(p726,p853)],
  [(p285,p463),(p543,p717)],
  [(p133,p210),(p442,p493)],
  [(p47,p140),(p353,p450)],
  [(p405,p435),(p716,p746)],
  [(p327,p479),(p613,p765)],
  [(p420,p488),(p540,p592)],
  [(p622,p720),(p840,p1014)],
  [(p300,p426),(p835,p965)],
  [(p187,p255),(p572,p632)],
  [(p86,p393),(p665,p838)],
  [(p234,p326),(p583,p1003)],
  [(p364,p379),(p551,p560)],
  [(p61,p509),(p683,p875)],
  [(p284,p394),(p844,p986)],
  [(p786,p845),(p912,p975)]]
theorem hard : HardOne (@project 5 0 true) (query 10) := by
  apply check_hard _ _ blocks <;> decide
end B501_10
end C03FiveFormal
