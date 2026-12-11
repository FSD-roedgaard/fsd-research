import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B300_9
private def p0 : Dom 3 0 false := ⟨0,by decide⟩
private def p6 : Dom 3 0 false := ⟨6,by decide⟩
private def p8 : Dom 3 0 false := ⟨8,by decide⟩
private def p15 : Dom 3 0 false := ⟨15,by decide⟩
private def p16 : Dom 3 0 false := ⟨16,by decide⟩
private def p17 : Dom 3 0 false := ⟨17,by decide⟩
private def p25 : Dom 3 0 false := ⟨25,by decide⟩
private def p34 : Dom 3 0 false := ⟨34,by decide⟩
private def p40 : Dom 3 0 false := ⟨40,by decide⟩
private def p58 : Dom 3 0 false := ⟨58,by decide⟩
private def p73 : Dom 3 0 false := ⟨73,by decide⟩
private def p81 : Dom 3 0 false := ⟨81,by decide⟩
private def p84 : Dom 3 0 false := ⟨84,by decide⟩
private def p89 : Dom 3 0 false := ⟨89,by decide⟩
private def p103 : Dom 3 0 false := ⟨103,by decide⟩
private def p108 : Dom 3 0 false := ⟨108,by decide⟩
private def p119 : Dom 3 0 false := ⟨119,by decide⟩
private def p123 : Dom 3 0 false := ⟨123,by decide⟩
private def p128 : Dom 3 0 false := ⟨128,by decide⟩
private def p129 : Dom 3 0 false := ⟨129,by decide⟩
private def p130 : Dom 3 0 false := ⟨130,by decide⟩
private def p145 : Dom 3 0 false := ⟨145,by decide⟩
private def p152 : Dom 3 0 false := ⟨152,by decide⟩
private def p153 : Dom 3 0 false := ⟨153,by decide⟩
private def p208 : Dom 3 0 false := ⟨208,by decide⟩
private def p216 : Dom 3 0 false := ⟨216,by decide⟩
private def p230 : Dom 3 0 false := ⟨230,by decide⟩
private def p240 : Dom 3 0 false := ⟨240,by decide⟩
private def p258 : Dom 3 0 false := ⟨258,by decide⟩
private def p264 : Dom 3 0 false := ⟨264,by decide⟩
private def p265 : Dom 3 0 false := ⟨265,by decide⟩
private def p266 : Dom 3 0 false := ⟨266,by decide⟩
private def p278 : Dom 3 0 false := ⟨278,by decide⟩
private def p281 : Dom 3 0 false := ⟨281,by decide⟩
private def p282 : Dom 3 0 false := ⟨282,by decide⟩
private def p285 : Dom 3 0 false := ⟨285,by decide⟩
private def p310 : Dom 3 0 false := ⟨310,by decide⟩
private def p329 : Dom 3 0 false := ⟨329,by decide⟩
private def p340 : Dom 3 0 false := ⟨340,by decide⟩
private def p349 : Dom 3 0 false := ⟨349,by decide⟩
private def p372 : Dom 3 0 false := ⟨372,by decide⟩
private def p375 : Dom 3 0 false := ⟨375,by decide⟩
private def p387 : Dom 3 0 false := ⟨387,by decide⟩
private def p418 : Dom 3 0 false := ⟨418,by decide⟩
private def p423 : Dom 3 0 false := ⟨423,by decide⟩
private def p448 : Dom 3 0 false := ⟨448,by decide⟩
private def p456 : Dom 3 0 false := ⟨456,by decide⟩
private def p493 : Dom 3 0 false := ⟨493,by decide⟩
private def p494 : Dom 3 0 false := ⟨494,by decide⟩
private def p502 : Dom 3 0 false := ⟨502,by decide⟩
private def p510 : Dom 3 0 false := ⟨510,by decide⟩
private def p512 : Dom 3 0 false := ⟨512,by decide⟩
private def p515 : Dom 3 0 false := ⟨515,by decide⟩
private def p517 : Dom 3 0 false := ⟨517,by decide⟩
private def p518 : Dom 3 0 false := ⟨518,by decide⟩
private def p522 : Dom 3 0 false := ⟨522,by decide⟩
private def p532 : Dom 3 0 false := ⟨532,by decide⟩
private def p533 : Dom 3 0 false := ⟨533,by decide⟩
private def p541 : Dom 3 0 false := ⟨541,by decide⟩
private def p554 : Dom 3 0 false := ⟨554,by decide⟩
private def p564 : Dom 3 0 false := ⟨564,by decide⟩
private def p574 : Dom 3 0 false := ⟨574,by decide⟩
private def p577 : Dom 3 0 false := ⟨577,by decide⟩
private def p597 : Dom 3 0 false := ⟨597,by decide⟩
private def p604 : Dom 3 0 false := ⟨604,by decide⟩
private def p615 : Dom 3 0 false := ⟨615,by decide⟩
private def p631 : Dom 3 0 false := ⟨631,by decide⟩
private def p639 : Dom 3 0 false := ⟨639,by decide⟩
private def p641 : Dom 3 0 false := ⟨641,by decide⟩
private def p649 : Dom 3 0 false := ⟨649,by decide⟩
private def p666 : Dom 3 0 false := ⟨666,by decide⟩
private def p695 : Dom 3 0 false := ⟨695,by decide⟩
private def p701 : Dom 3 0 false := ⟨701,by decide⟩
private def p703 : Dom 3 0 false := ⟨703,by decide⟩
private def p704 : Dom 3 0 false := ⟨704,by decide⟩
private def p758 : Dom 3 0 false := ⟨758,by decide⟩
private def p765 : Dom 3 0 false := ⟨765,by decide⟩
private def p774 : Dom 3 0 false := ⟨774,by decide⟩
private def p780 : Dom 3 0 false := ⟨780,by decide⟩
private def p795 : Dom 3 0 false := ⟨795,by decide⟩
private def p799 : Dom 3 0 false := ⟨799,by decide⟩
private def p806 : Dom 3 0 false := ⟨806,by decide⟩
private def p810 : Dom 3 0 false := ⟨810,by decide⟩
private def p822 : Dom 3 0 false := ⟨822,by decide⟩
private def p830 : Dom 3 0 false := ⟨830,by decide⟩
private def p832 : Dom 3 0 false := ⟨832,by decide⟩
private def p837 : Dom 3 0 false := ⟨837,by decide⟩
private def p857 : Dom 3 0 false := ⟨857,by decide⟩
private def p884 : Dom 3 0 false := ⟨884,by decide⟩
private def p887 : Dom 3 0 false := ⟨887,by decide⟩
private def p891 : Dom 3 0 false := ⟨891,by decide⟩
private def p892 : Dom 3 0 false := ⟨892,by decide⟩
private def p898 : Dom 3 0 false := ⟨898,by decide⟩
private def p913 : Dom 3 0 false := ⟨913,by decide⟩
private def p935 : Dom 3 0 false := ⟨935,by decide⟩
private def p943 : Dom 3 0 false := ⟨943,by decide⟩
private def p951 : Dom 3 0 false := ⟨951,by decide⟩
private def p992 : Dom 3 0 false := ⟨992,by decide⟩
private def p1006 : Dom 3 0 false := ⟨1006,by decide⟩
private def p1019 : Dom 3 0 false := ⟨1019,by decide⟩
private def p1021 : Dom 3 0 false := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 3 0 false)) := [
  [(p152,p265),(p574,p943)],
  [(p89,p329),(p597,p837)],
  [(p81,p208),(p806,p935)],
  [(p216,p230),(p641,p703)],
  [(p264,p375),(p913,p1006)],
  [(p40,p153),(p518,p695)],
  [(p16,p448),(p639,p943)],
  [(p512,p564),(p649,p701)],
  [(p130,p418),(p604,p892)],
  [(p8,p73),(p822,p887)],
  [(p129,p502),(p704,p951)],
  [(p108,p372),(p577,p857)],
  [(p0,p494),(p533,p1019)],
  [(p123,p349),(p554,p780)],
  [(p58,p310),(p631,p891)],
  [(p145,p456),(p615,p830)],
  [(p17,p423),(p758,p832)],
  [(p25,p128),(p795,p898)],
  [(p103,p278),(p517,p884)],
  [(p119,p387),(p532,p992)],
  [(p266,p281),(p493,p510)],
  [(p6,p285),(p541,p774)],
  [(p34,p258),(p522,p810)],
  [(p282,p387),(p515,p666)],
  [(p84,p340),(p765,p1021)],
  [(p15,p240),(p799,p992)]]
theorem hard : HardOne (@project 3 0 false) (query 9) := by
  apply check_hard _ _ blocks <;> decide
end B300_9
namespace B300_18
private def p0 : Dom 3 0 false := ⟨0,by decide⟩
private def p1 : Dom 3 0 false := ⟨1,by decide⟩
private def p9 : Dom 3 0 false := ⟨9,by decide⟩
private def p31 : Dom 3 0 false := ⟨31,by decide⟩
private def p54 : Dom 3 0 false := ⟨54,by decide⟩
private def p56 : Dom 3 0 false := ⟨56,by decide⟩
private def p62 : Dom 3 0 false := ⟨62,by decide⟩
private def p81 : Dom 3 0 false := ⟨81,by decide⟩
private def p93 : Dom 3 0 false := ⟨93,by decide⟩
private def p100 : Dom 3 0 false := ⟨100,by decide⟩
private def p103 : Dom 3 0 false := ⟨103,by decide⟩
private def p112 : Dom 3 0 false := ⟨112,by decide⟩
private def p115 : Dom 3 0 false := ⟨115,by decide⟩
private def p124 : Dom 3 0 false := ⟨124,by decide⟩
private def p129 : Dom 3 0 false := ⟨129,by decide⟩
private def p136 : Dom 3 0 false := ⟨136,by decide⟩
private def p144 : Dom 3 0 false := ⟨144,by decide⟩
private def p146 : Dom 3 0 false := ⟨146,by decide⟩
private def p178 : Dom 3 0 false := ⟨178,by decide⟩
private def p186 : Dom 3 0 false := ⟨186,by decide⟩
private def p199 : Dom 3 0 false := ⟨199,by decide⟩
private def p207 : Dom 3 0 false := ⟨207,by decide⟩
private def p209 : Dom 3 0 false := ⟨209,by decide⟩
private def p224 : Dom 3 0 false := ⟨224,by decide⟩
private def p227 : Dom 3 0 false := ⟨227,by decide⟩
private def p238 : Dom 3 0 false := ⟨238,by decide⟩
private def p253 : Dom 3 0 false := ⟨253,by decide⟩
private def p258 : Dom 3 0 false := ⟨258,by decide⟩
private def p266 : Dom 3 0 false := ⟨266,by decide⟩
private def p267 : Dom 3 0 false := ⟨267,by decide⟩
private def p278 : Dom 3 0 false := ⟨278,by decide⟩
private def p285 : Dom 3 0 false := ⟨285,by decide⟩
private def p302 : Dom 3 0 false := ⟨302,by decide⟩
private def p304 : Dom 3 0 false := ⟨304,by decide⟩
private def p312 : Dom 3 0 false := ⟨312,by decide⟩
private def p324 : Dom 3 0 false := ⟨324,by decide⟩
private def p352 : Dom 3 0 false := ⟨352,by decide⟩
private def p356 : Dom 3 0 false := ⟨356,by decide⟩
private def p364 : Dom 3 0 false := ⟨364,by decide⟩
private def p371 : Dom 3 0 false := ⟨371,by decide⟩
private def p384 : Dom 3 0 false := ⟨384,by decide⟩
private def p392 : Dom 3 0 false := ⟨392,by decide⟩
private def p395 : Dom 3 0 false := ⟨395,by decide⟩
private def p400 : Dom 3 0 false := ⟨400,by decide⟩
private def p401 : Dom 3 0 false := ⟨401,by decide⟩
private def p408 : Dom 3 0 false := ⟨408,by decide⟩
private def p437 : Dom 3 0 false := ⟨437,by decide⟩
private def p449 : Dom 3 0 false := ⟨449,by decide⟩
private def p471 : Dom 3 0 false := ⟨471,by decide⟩
private def p479 : Dom 3 0 false := ⟨479,by decide⟩
private def p480 : Dom 3 0 false := ⟨480,by decide⟩
private def p493 : Dom 3 0 false := ⟨493,by decide⟩
private def p502 : Dom 3 0 false := ⟨502,by decide⟩
private def p520 : Dom 3 0 false := ⟨520,by decide⟩
private def p531 : Dom 3 0 false := ⟨531,by decide⟩
private def p535 : Dom 3 0 false := ⟨535,by decide⟩
private def p538 : Dom 3 0 false := ⟨538,by decide⟩
private def p552 : Dom 3 0 false := ⟨552,by decide⟩
private def p562 : Dom 3 0 false := ⟨562,by decide⟩
private def p596 : Dom 3 0 false := ⟨596,by decide⟩
private def p601 : Dom 3 0 false := ⟨601,by decide⟩
private def p628 : Dom 3 0 false := ⟨628,by decide⟩
private def p636 : Dom 3 0 false := ⟨636,by decide⟩
private def p648 : Dom 3 0 false := ⟨648,by decide⟩
private def p659 : Dom 3 0 false := ⟨659,by decide⟩
private def p666 : Dom 3 0 false := ⟨666,by decide⟩
private def p672 : Dom 3 0 false := ⟨672,by decide⟩
private def p680 : Dom 3 0 false := ⟨680,by decide⟩
private def p711 : Dom 3 0 false := ⟨711,by decide⟩
private def p747 : Dom 3 0 false := ⟨747,by decide⟩
private def p755 : Dom 3 0 false := ⟨755,by decide⟩
private def p757 : Dom 3 0 false := ⟨757,by decide⟩
private def p760 : Dom 3 0 false := ⟨760,by decide⟩
private def p765 : Dom 3 0 false := ⟨765,by decide⟩
private def p777 : Dom 3 0 false := ⟨777,by decide⟩
private def p778 : Dom 3 0 false := ⟨778,by decide⟩
private def p779 : Dom 3 0 false := ⟨779,by decide⟩
private def p783 : Dom 3 0 false := ⟨783,by decide⟩
private def p793 : Dom 3 0 false := ⟨793,by decide⟩
private def p806 : Dom 3 0 false := ⟨806,by decide⟩
private def p816 : Dom 3 0 false := ⟨816,by decide⟩
private def p832 : Dom 3 0 false := ⟨832,by decide⟩
private def p833 : Dom 3 0 false := ⟨833,by decide⟩
private def p837 : Dom 3 0 false := ⟨837,by decide⟩
private def p841 : Dom 3 0 false := ⟨841,by decide⟩
private def p845 : Dom 3 0 false := ⟨845,by decide⟩
private def p872 : Dom 3 0 false := ⟨872,by decide⟩
private def p876 : Dom 3 0 false := ⟨876,by decide⟩
private def p891 : Dom 3 0 false := ⟨891,by decide⟩
private def p895 : Dom 3 0 false := ⟨895,by decide⟩
private def p913 : Dom 3 0 false := ⟨913,by decide⟩
private def p920 : Dom 3 0 false := ⟨920,by decide⟩
private def p930 : Dom 3 0 false := ⟨930,by decide⟩
private def p943 : Dom 3 0 false := ⟨943,by decide⟩
private def p952 : Dom 3 0 false := ⟨952,by decide⟩
private def p968 : Dom 3 0 false := ⟨968,by decide⟩
private def p969 : Dom 3 0 false := ⟨969,by decide⟩
private def p977 : Dom 3 0 false := ⟨977,by decide⟩
private def p995 : Dom 3 0 false := ⟨995,by decide⟩
private def p1014 : Dom 3 0 false := ⟨1014,by decide⟩
private def p1019 : Dom 3 0 false := ⟨1019,by decide⟩
private def p1022 : Dom 3 0 false := ⟨1022,by decide⟩
private def blocks : List (Block (Dom 3 0 false)) := [
  [(p199,p324),(p648,p779)],
  [(p209,p304),(p666,p891)],
  [(p0,p112),(p952,p968)],
  [(p793,p895),(p943,p969)],
  [(p62,p480),(p760,p806)],
  [(p1,p93),(p552,p628)],
  [(p238,p479),(p659,p930)],
  [(p178,p258),(p757,p837)],
  [(p471,p493),(p711,p765)],
  [(p136,p400),(p535,p783)],
  [(p81,p449),(p520,p920)],
  [(p54,p364),(p531,p841)],
  [(p129,p267),(p636,p1014)],
  [(p356,p502),(p876,p1022)],
  [(p266,p401),(p778,p913)],
  [(p146,p480),(p538,p872)],
  [(p207,p302),(p672,p833)],
  [(p31,p352),(p562,p845)],
  [(p124,p186),(p371,p437)],
  [(p227,p312),(p747,p816)],
  [(p56,p224),(p777,p977)],
  [(p115,p253),(p278,p408)],
  [(p601,p680),(p778,p1019)],
  [(p100,p103),(p392,p395)],
  [(p9,p285),(p596,p832)],
  [(p144,p384),(p755,p995)]]
theorem hard : HardOne (@project 3 0 false) (query 18) := by
  apply check_hard _ _ blocks <;> decide
end B300_18
end C03FiveFormal
