import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B231_5
private def p8 : Dom 2 3 true := ⟨8,by decide⟩
private def p10 : Dom 2 3 true := ⟨10,by decide⟩
private def p18 : Dom 2 3 true := ⟨18,by decide⟩
private def p30 : Dom 2 3 true := ⟨30,by decide⟩
private def p33 : Dom 2 3 true := ⟨33,by decide⟩
private def p35 : Dom 2 3 true := ⟨35,by decide⟩
private def p68 : Dom 2 3 true := ⟨68,by decide⟩
private def p69 : Dom 2 3 true := ⟨69,by decide⟩
private def p98 : Dom 2 3 true := ⟨98,by decide⟩
private def p112 : Dom 2 3 true := ⟨112,by decide⟩
private def p115 : Dom 2 3 true := ⟨115,by decide⟩
private def p118 : Dom 2 3 true := ⟨118,by decide⟩
private def p121 : Dom 2 3 true := ⟨121,by decide⟩
private def p124 : Dom 2 3 true := ⟨124,by decide⟩
private def p137 : Dom 2 3 true := ⟨137,by decide⟩
private def p147 : Dom 2 3 true := ⟨147,by decide⟩
private def p161 : Dom 2 3 true := ⟨161,by decide⟩
private def p164 : Dom 2 3 true := ⟨164,by decide⟩
private def p166 : Dom 2 3 true := ⟨166,by decide⟩
private def p178 : Dom 2 3 true := ⟨178,by decide⟩
private def p183 : Dom 2 3 true := ⟨183,by decide⟩
private def p206 : Dom 2 3 true := ⟨206,by decide⟩
private def p208 : Dom 2 3 true := ⟨208,by decide⟩
private def p215 : Dom 2 3 true := ⟨215,by decide⟩
private def p220 : Dom 2 3 true := ⟨220,by decide⟩
private def p221 : Dom 2 3 true := ⟨221,by decide⟩
private def p225 : Dom 2 3 true := ⟨225,by decide⟩
private def p243 : Dom 2 3 true := ⟨243,by decide⟩
private def p255 : Dom 2 3 true := ⟨255,by decide⟩
private def p262 : Dom 2 3 true := ⟨262,by decide⟩
private def p263 : Dom 2 3 true := ⟨263,by decide⟩
private def p267 : Dom 2 3 true := ⟨267,by decide⟩
private def p274 : Dom 2 3 true := ⟨274,by decide⟩
private def p285 : Dom 2 3 true := ⟨285,by decide⟩
private def p296 : Dom 2 3 true := ⟨296,by decide⟩
private def p303 : Dom 2 3 true := ⟨303,by decide⟩
private def p304 : Dom 2 3 true := ⟨304,by decide⟩
private def p306 : Dom 2 3 true := ⟨306,by decide⟩
private def p309 : Dom 2 3 true := ⟨309,by decide⟩
private def p316 : Dom 2 3 true := ⟨316,by decide⟩
private def p324 : Dom 2 3 true := ⟨324,by decide⟩
private def p328 : Dom 2 3 true := ⟨328,by decide⟩
private def p346 : Dom 2 3 true := ⟨346,by decide⟩
private def p359 : Dom 2 3 true := ⟨359,by decide⟩
private def p383 : Dom 2 3 true := ⟨383,by decide⟩
private def p388 : Dom 2 3 true := ⟨388,by decide⟩
private def p392 : Dom 2 3 true := ⟨392,by decide⟩
private def p400 : Dom 2 3 true := ⟨400,by decide⟩
private def p415 : Dom 2 3 true := ⟨415,by decide⟩
private def p419 : Dom 2 3 true := ⟨419,by decide⟩
private def p429 : Dom 2 3 true := ⟨429,by decide⟩
private def p441 : Dom 2 3 true := ⟨441,by decide⟩
private def p451 : Dom 2 3 true := ⟨451,by decide⟩
private def p482 : Dom 2 3 true := ⟨482,by decide⟩
private def p484 : Dom 2 3 true := ⟨484,by decide⟩
private def p496 : Dom 2 3 true := ⟨496,by decide⟩
private def p519 : Dom 2 3 true := ⟨519,by decide⟩
private def p541 : Dom 2 3 true := ⟨541,by decide⟩
private def p548 : Dom 2 3 true := ⟨548,by decide⟩
private def p562 : Dom 2 3 true := ⟨562,by decide⟩
private def p574 : Dom 2 3 true := ⟨574,by decide⟩
private def p580 : Dom 2 3 true := ⟨580,by decide⟩
private def p590 : Dom 2 3 true := ⟨590,by decide⟩
private def p609 : Dom 2 3 true := ⟨609,by decide⟩
private def p615 : Dom 2 3 true := ⟨615,by decide⟩
private def p619 : Dom 2 3 true := ⟨619,by decide⟩
private def p629 : Dom 2 3 true := ⟨629,by decide⟩
private def p633 : Dom 2 3 true := ⟨633,by decide⟩
private def p634 : Dom 2 3 true := ⟨634,by decide⟩
private def p648 : Dom 2 3 true := ⟨648,by decide⟩
private def p650 : Dom 2 3 true := ⟨650,by decide⟩
private def p669 : Dom 2 3 true := ⟨669,by decide⟩
private def p670 : Dom 2 3 true := ⟨670,by decide⟩
private def p708 : Dom 2 3 true := ⟨708,by decide⟩
private def p720 : Dom 2 3 true := ⟨720,by decide⟩
private def p727 : Dom 2 3 true := ⟨727,by decide⟩
private def p740 : Dom 2 3 true := ⟨740,by decide⟩
private def p744 : Dom 2 3 true := ⟨744,by decide⟩
private def p752 : Dom 2 3 true := ⟨752,by decide⟩
private def p757 : Dom 2 3 true := ⟨757,by decide⟩
private def p758 : Dom 2 3 true := ⟨758,by decide⟩
private def p784 : Dom 2 3 true := ⟨784,by decide⟩
private def p796 : Dom 2 3 true := ⟨796,by decide⟩
private def p799 : Dom 2 3 true := ⟨799,by decide⟩
private def p813 : Dom 2 3 true := ⟨813,by decide⟩
private def p815 : Dom 2 3 true := ⟨815,by decide⟩
private def p828 : Dom 2 3 true := ⟨828,by decide⟩
private def p841 : Dom 2 3 true := ⟨841,by decide⟩
private def p865 : Dom 2 3 true := ⟨865,by decide⟩
private def p868 : Dom 2 3 true := ⟨868,by decide⟩
private def p880 : Dom 2 3 true := ⟨880,by decide⟩
private def p901 : Dom 2 3 true := ⟨901,by decide⟩
private def p902 : Dom 2 3 true := ⟨902,by decide⟩
private def p903 : Dom 2 3 true := ⟨903,by decide⟩
private def p915 : Dom 2 3 true := ⟨915,by decide⟩
private def p932 : Dom 2 3 true := ⟨932,by decide⟩
private def p934 : Dom 2 3 true := ⟨934,by decide⟩
private def p936 : Dom 2 3 true := ⟨936,by decide⟩
private def p956 : Dom 2 3 true := ⟨956,by decide⟩
private def p962 : Dom 2 3 true := ⟨962,by decide⟩
private def p964 : Dom 2 3 true := ⟨964,by decide⟩
private def p988 : Dom 2 3 true := ⟨988,by decide⟩
private def p1018 : Dom 2 3 true := ⟨1018,by decide⟩
private def p1023 : Dom 2 3 true := ⟨1023,by decide⟩
private def blocks : List (Block (Dom 2 3 true)) := [
  [(p304,p316),(p932,p936)],
  [(p208,p243),(p541,p574)],
  [(p166,p220),(p285,p359)],
  [(p10,p137),(p619,p744)],
  [(p255,p267),(p740,p784)],
  [(p112,p225),(p615,p758)],
  [(p328,p419),(p629,p670)],
  [(p263,p296),(p590,p609)],
  [(p98,p118),(p388,p400)],
  [(p306,p392),(p796,p934)],
  [(p33,p441),(p580,p988)],
  [(p650,p752),(p901,p1023)],
  [(p69,p206),(p841,p962)],
  [(p8,p324),(p648,p964)],
  [(p161,p309),(p757,p865)],
  [(p164,p346),(p633,p903)],
  [(p519,p758),(p813,p988)],
  [(p115,p429),(p548,p1018)],
  [(p35,p147),(p303,p415)],
  [(p221,p274),(p720,p799)],
  [(p18,p215),(p262,p451)],
  [(p121,p124),(p178,p183)],
  [(p708,p727),(p815,p828)],
  [(p30,p482),(p634,p902)],
  [(p68,p383),(p669,p934)],
  [(p484,p496),(p868,p880)],
  [(p541,p562),(p915,p956)]]
theorem hard : HardOne (@project 2 3 true) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B231_5
namespace B231_24
private def p7 : Dom 2 3 true := ⟨7,by decide⟩
private def p29 : Dom 2 3 true := ⟨29,by decide⟩
private def p30 : Dom 2 3 true := ⟨30,by decide⟩
private def p33 : Dom 2 3 true := ⟨33,by decide⟩
private def p36 : Dom 2 3 true := ⟨36,by decide⟩
private def p45 : Dom 2 3 true := ⟨45,by decide⟩
private def p47 : Dom 2 3 true := ⟨47,by decide⟩
private def p48 : Dom 2 3 true := ⟨48,by decide⟩
private def p55 : Dom 2 3 true := ⟨55,by decide⟩
private def p59 : Dom 2 3 true := ⟨59,by decide⟩
private def p69 : Dom 2 3 true := ⟨69,by decide⟩
private def p79 : Dom 2 3 true := ⟨79,by decide⟩
private def p92 : Dom 2 3 true := ⟨92,by decide⟩
private def p112 : Dom 2 3 true := ⟨112,by decide⟩
private def p115 : Dom 2 3 true := ⟨115,by decide⟩
private def p127 : Dom 2 3 true := ⟨127,by decide⟩
private def p138 : Dom 2 3 true := ⟨138,by decide⟩
private def p145 : Dom 2 3 true := ⟨145,by decide⟩
private def p159 : Dom 2 3 true := ⟨159,by decide⟩
private def p163 : Dom 2 3 true := ⟨163,by decide⟩
private def p173 : Dom 2 3 true := ⟨173,by decide⟩
private def p181 : Dom 2 3 true := ⟨181,by decide⟩
private def p183 : Dom 2 3 true := ⟨183,by decide⟩
private def p185 : Dom 2 3 true := ⟨185,by decide⟩
private def p188 : Dom 2 3 true := ⟨188,by decide⟩
private def p194 : Dom 2 3 true := ⟨194,by decide⟩
private def p195 : Dom 2 3 true := ⟨195,by decide⟩
private def p208 : Dom 2 3 true := ⟨208,by decide⟩
private def p214 : Dom 2 3 true := ⟨214,by decide⟩
private def p220 : Dom 2 3 true := ⟨220,by decide⟩
private def p235 : Dom 2 3 true := ⟨235,by decide⟩
private def p252 : Dom 2 3 true := ⟨252,by decide⟩
private def p262 : Dom 2 3 true := ⟨262,by decide⟩
private def p266 : Dom 2 3 true := ⟨266,by decide⟩
private def p267 : Dom 2 3 true := ⟨267,by decide⟩
private def p289 : Dom 2 3 true := ⟨289,by decide⟩
private def p292 : Dom 2 3 true := ⟨292,by decide⟩
private def p296 : Dom 2 3 true := ⟨296,by decide⟩
private def p303 : Dom 2 3 true := ⟨303,by decide⟩
private def p309 : Dom 2 3 true := ⟨309,by decide⟩
private def p324 : Dom 2 3 true := ⟨324,by decide⟩
private def p329 : Dom 2 3 true := ⟨329,by decide⟩
private def p334 : Dom 2 3 true := ⟨334,by decide⟩
private def p353 : Dom 2 3 true := ⟨353,by decide⟩
private def p356 : Dom 2 3 true := ⟨356,by decide⟩
private def p366 : Dom 2 3 true := ⟨366,by decide⟩
private def p394 : Dom 2 3 true := ⟨394,by decide⟩
private def p403 : Dom 2 3 true := ⟨403,by decide⟩
private def p420 : Dom 2 3 true := ⟨420,by decide⟩
private def p424 : Dom 2 3 true := ⟨424,by decide⟩
private def p434 : Dom 2 3 true := ⟨434,by decide⟩
private def p439 : Dom 2 3 true := ⟨439,by decide⟩
private def p453 : Dom 2 3 true := ⟨453,by decide⟩
private def p462 : Dom 2 3 true := ⟨462,by decide⟩
private def p484 : Dom 2 3 true := ⟨484,by decide⟩
private def p491 : Dom 2 3 true := ⟨491,by decide⟩
private def p499 : Dom 2 3 true := ⟨499,by decide⟩
private def p506 : Dom 2 3 true := ⟨506,by decide⟩
private def p516 : Dom 2 3 true := ⟨516,by decide⟩
private def p519 : Dom 2 3 true := ⟨519,by decide⟩
private def p529 : Dom 2 3 true := ⟨529,by decide⟩
private def p545 : Dom 2 3 true := ⟨545,by decide⟩
private def p560 : Dom 2 3 true := ⟨560,by decide⟩
private def p571 : Dom 2 3 true := ⟨571,by decide⟩
private def p581 : Dom 2 3 true := ⟨581,by decide⟩
private def p584 : Dom 2 3 true := ⟨584,by decide⟩
private def p590 : Dom 2 3 true := ⟨590,by decide⟩
private def p598 : Dom 2 3 true := ⟨598,by decide⟩
private def p604 : Dom 2 3 true := ⟨604,by decide⟩
private def p609 : Dom 2 3 true := ⟨609,by decide⟩
private def p610 : Dom 2 3 true := ⟨610,by decide⟩
private def p630 : Dom 2 3 true := ⟨630,by decide⟩
private def p649 : Dom 2 3 true := ⟨649,by decide⟩
private def p650 : Dom 2 3 true := ⟨650,by decide⟩
private def p657 : Dom 2 3 true := ⟨657,by decide⟩
private def p676 : Dom 2 3 true := ⟨676,by decide⟩
private def p678 : Dom 2 3 true := ⟨678,by decide⟩
private def p685 : Dom 2 3 true := ⟨685,by decide⟩
private def p713 : Dom 2 3 true := ⟨713,by decide⟩
private def p720 : Dom 2 3 true := ⟨720,by decide⟩
private def p721 : Dom 2 3 true := ⟨721,by decide⟩
private def p730 : Dom 2 3 true := ⟨730,by decide⟩
private def p752 : Dom 2 3 true := ⟨752,by decide⟩
private def p757 : Dom 2 3 true := ⟨757,by decide⟩
private def p758 : Dom 2 3 true := ⟨758,by decide⟩
private def p778 : Dom 2 3 true := ⟨778,by decide⟩
private def p786 : Dom 2 3 true := ⟨786,by decide⟩
private def p787 : Dom 2 3 true := ⟨787,by decide⟩
private def p799 : Dom 2 3 true := ⟨799,by decide⟩
private def p803 : Dom 2 3 true := ⟨803,by decide⟩
private def p821 : Dom 2 3 true := ⟨821,by decide⟩
private def p825 : Dom 2 3 true := ⟨825,by decide⟩
private def p834 : Dom 2 3 true := ⟨834,by decide⟩
private def p846 : Dom 2 3 true := ⟨846,by decide⟩
private def p865 : Dom 2 3 true := ⟨865,by decide⟩
private def p878 : Dom 2 3 true := ⟨878,by decide⟩
private def p915 : Dom 2 3 true := ⟨915,by decide⟩
private def p925 : Dom 2 3 true := ⟨925,by decide⟩
private def p927 : Dom 2 3 true := ⟨927,by decide⟩
private def p949 : Dom 2 3 true := ⟨949,by decide⟩
private def p988 : Dom 2 3 true := ⟨988,by decide⟩
private def p989 : Dom 2 3 true := ⟨989,by decide⟩
private def p1005 : Dom 2 3 true := ⟨1005,by decide⟩
private def p1006 : Dom 2 3 true := ⟨1006,by decide⟩
private def blocks : List (Block (Dom 2 3 true)) := [
  [(p30,p115),(p803,p846)],
  [(p220,p403),(p630,p825)],
  [(p33,p79),(p394,p484)],
  [(p29,p195),(p516,p730)],
  [(p45,p462),(p752,p787)],
  [(p434,p453),(p678,p721)],
  [(p173,p484),(p598,p799)],
  [(p208,p262),(p581,p915)],
  [(p7,p309),(p519,p821)],
  [(p604,p720),(p865,p1005)],
  [(p69,p145),(p545,p757)],
  [(p685,p758),(p949,p1006)],
  [(p92,p266),(p650,p988)],
  [(p112,p127),(p353,p366)],
  [(p48,p194),(p571,p713)],
  [(p185,p235),(p560,p610)],
  [(p159,p181),(p267,p289)],
  [(p324,p424),(p584,p676)],
  [(p55,p138),(p334,p499)],
  [(p59,p163),(p303,p439)],
  [(p590,p657),(p834,p925)],
  [(p329,p506),(p878,p989)],
  [(p214,p296),(p609,p927)],
  [(p252,p356),(p650,p786)],
  [(p115,p188),(p292,p491)],
  [(p36,p420),(p650,p778)],
  [(p47,p183),(p529,p649)]]
theorem hard : HardOne (@project 2 3 true) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B231_24
end C03FiveFormal
