import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B210_5
private def p8 : Dom 2 1 false := ⟨8,by decide⟩
private def p25 : Dom 2 1 false := ⟨25,by decide⟩
private def p26 : Dom 2 1 false := ⟨26,by decide⟩
private def p32 : Dom 2 1 false := ⟨32,by decide⟩
private def p37 : Dom 2 1 false := ⟨37,by decide⟩
private def p39 : Dom 2 1 false := ⟨39,by decide⟩
private def p40 : Dom 2 1 false := ⟨40,by decide⟩
private def p70 : Dom 2 1 false := ⟨70,by decide⟩
private def p71 : Dom 2 1 false := ⟨71,by decide⟩
private def p79 : Dom 2 1 false := ⟨79,by decide⟩
private def p81 : Dom 2 1 false := ⟨81,by decide⟩
private def p101 : Dom 2 1 false := ⟨101,by decide⟩
private def p102 : Dom 2 1 false := ⟨102,by decide⟩
private def p109 : Dom 2 1 false := ⟨109,by decide⟩
private def p125 : Dom 2 1 false := ⟨125,by decide⟩
private def p154 : Dom 2 1 false := ⟨154,by decide⟩
private def p162 : Dom 2 1 false := ⟨162,by decide⟩
private def p170 : Dom 2 1 false := ⟨170,by decide⟩
private def p175 : Dom 2 1 false := ⟨175,by decide⟩
private def p199 : Dom 2 1 false := ⟨199,by decide⟩
private def p201 : Dom 2 1 false := ⟨201,by decide⟩
private def p207 : Dom 2 1 false := ⟨207,by decide⟩
private def p214 : Dom 2 1 false := ⟨214,by decide⟩
private def p216 : Dom 2 1 false := ⟨216,by decide⟩
private def p224 : Dom 2 1 false := ⟨224,by decide⟩
private def p235 : Dom 2 1 false := ⟨235,by decide⟩
private def p238 : Dom 2 1 false := ⟨238,by decide⟩
private def p245 : Dom 2 1 false := ⟨245,by decide⟩
private def p251 : Dom 2 1 false := ⟨251,by decide⟩
private def p288 : Dom 2 1 false := ⟨288,by decide⟩
private def p293 : Dom 2 1 false := ⟨293,by decide⟩
private def p301 : Dom 2 1 false := ⟨301,by decide⟩
private def p303 : Dom 2 1 false := ⟨303,by decide⟩
private def p311 : Dom 2 1 false := ⟨311,by decide⟩
private def p326 : Dom 2 1 false := ⟨326,by decide⟩
private def p343 : Dom 2 1 false := ⟨343,by decide⟩
private def p345 : Dom 2 1 false := ⟨345,by decide⟩
private def p350 : Dom 2 1 false := ⟨350,by decide⟩
private def p351 : Dom 2 1 false := ⟨351,by decide⟩
private def p381 : Dom 2 1 false := ⟨381,by decide⟩
private def p386 : Dom 2 1 false := ⟨386,by decide⟩
private def p393 : Dom 2 1 false := ⟨393,by decide⟩
private def p403 : Dom 2 1 false := ⟨403,by decide⟩
private def p410 : Dom 2 1 false := ⟨410,by decide⟩
private def p437 : Dom 2 1 false := ⟨437,by decide⟩
private def p442 : Dom 2 1 false := ⟨442,by decide⟩
private def p447 : Dom 2 1 false := ⟨447,by decide⟩
private def p455 : Dom 2 1 false := ⟨455,by decide⟩
private def p473 : Dom 2 1 false := ⟨473,by decide⟩
private def p479 : Dom 2 1 false := ⟨479,by decide⟩
private def p483 : Dom 2 1 false := ⟨483,by decide⟩
private def p488 : Dom 2 1 false := ⟨488,by decide⟩
private def p493 : Dom 2 1 false := ⟨493,by decide⟩
private def p509 : Dom 2 1 false := ⟨509,by decide⟩
private def p530 : Dom 2 1 false := ⟨530,by decide⟩
private def p546 : Dom 2 1 false := ⟨546,by decide⟩
private def p552 : Dom 2 1 false := ⟨552,by decide⟩
private def p554 : Dom 2 1 false := ⟨554,by decide⟩
private def p560 : Dom 2 1 false := ⟨560,by decide⟩
private def p583 : Dom 2 1 false := ⟨583,by decide⟩
private def p591 : Dom 2 1 false := ⟨591,by decide⟩
private def p600 : Dom 2 1 false := ⟨600,by decide⟩
private def p607 : Dom 2 1 false := ⟨607,by decide⟩
private def p616 : Dom 2 1 false := ⟨616,by decide⟩
private def p621 : Dom 2 1 false := ⟨621,by decide⟩
private def p627 : Dom 2 1 false := ⟨627,by decide⟩
private def p629 : Dom 2 1 false := ⟨629,by decide⟩
private def p648 : Dom 2 1 false := ⟨648,by decide⟩
private def p672 : Dom 2 1 false := ⟨672,by decide⟩
private def p685 : Dom 2 1 false := ⟨685,by decide⟩
private def p696 : Dom 2 1 false := ⟨696,by decide⟩
private def p704 : Dom 2 1 false := ⟨704,by decide⟩
private def p705 : Dom 2 1 false := ⟨705,by decide⟩
private def p710 : Dom 2 1 false := ⟨710,by decide⟩
private def p741 : Dom 2 1 false := ⟨741,by decide⟩
private def p768 : Dom 2 1 false := ⟨768,by decide⟩
private def p770 : Dom 2 1 false := ⟨770,by decide⟩
private def p778 : Dom 2 1 false := ⟨778,by decide⟩
private def p784 : Dom 2 1 false := ⟨784,by decide⟩
private def p807 : Dom 2 1 false := ⟨807,by decide⟩
private def p813 : Dom 2 1 false := ⟨813,by decide⟩
private def p818 : Dom 2 1 false := ⟨818,by decide⟩
private def p821 : Dom 2 1 false := ⟨821,by decide⟩
private def p823 : Dom 2 1 false := ⟨823,by decide⟩
private def p832 : Dom 2 1 false := ⟨832,by decide⟩
private def p839 : Dom 2 1 false := ⟨839,by decide⟩
private def p840 : Dom 2 1 false := ⟨840,by decide⟩
private def p846 : Dom 2 1 false := ⟨846,by decide⟩
private def p857 : Dom 2 1 false := ⟨857,by decide⟩
private def p867 : Dom 2 1 false := ⟨867,by decide⟩
private def p872 : Dom 2 1 false := ⟨872,by decide⟩
private def p880 : Dom 2 1 false := ⟨880,by decide⟩
private def p886 : Dom 2 1 false := ⟨886,by decide⟩
private def p888 : Dom 2 1 false := ⟨888,by decide⟩
private def p891 : Dom 2 1 false := ⟨891,by decide⟩
private def p894 : Dom 2 1 false := ⟨894,by decide⟩
private def p897 : Dom 2 1 false := ⟨897,by decide⟩
private def p898 : Dom 2 1 false := ⟨898,by decide⟩
private def p904 : Dom 2 1 false := ⟨904,by decide⟩
private def p920 : Dom 2 1 false := ⟨920,by decide⟩
private def p928 : Dom 2 1 false := ⟨928,by decide⟩
private def p933 : Dom 2 1 false := ⟨933,by decide⟩
private def p935 : Dom 2 1 false := ⟨935,by decide⟩
private def p954 : Dom 2 1 false := ⟨954,by decide⟩
private def p966 : Dom 2 1 false := ⟨966,by decide⟩
private def p967 : Dom 2 1 false := ⟨967,by decide⟩
private def p968 : Dom 2 1 false := ⟨968,by decide⟩
private def p969 : Dom 2 1 false := ⟨969,by decide⟩
private def p991 : Dom 2 1 false := ⟨991,by decide⟩
private def p992 : Dom 2 1 false := ⟨992,by decide⟩
private def p1003 : Dom 2 1 false := ⟨1003,by decide⟩
private def p1011 : Dom 2 1 false := ⟨1011,by decide⟩
private def p1014 : Dom 2 1 false := ⟨1014,by decide⟩
private def p1019 : Dom 2 1 false := ⟨1019,by decide⟩
private def p1021 : Dom 2 1 false := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 2 1 false)) := [
  [(p301,p345),(p393,p509)],
  [(p79,p311),(p560,p840)],
  [(p343,p403),(p818,p1014)],
  [(p886,p888),(p966,p968)],
  [(p288,p473),(p770,p1019)],
  [(p778,p880),(p933,p991)],
  [(p25,p199),(p894,p928)],
  [(p224,p386),(p591,p813)],
  [(p8,p162),(p857,p1011)],
  [(p109,p442),(p554,p1021)],
  [(p170,p207),(p546,p583)],
  [(p201,p479),(p629,p867)],
  [(p235,p238),(p616,p621)],
  [(p26,p214),(p846,p898)],
  [(p326,p381),(p897,p954)],
  [(p437,p488),(p821,p872)],
  [(p530,p685),(p807,p920)],
  [(p351,p493),(p627,p705)],
  [(p303,p447),(p891,p1003)],
  [(p32,p293),(p741,p992)],
  [(p40,p81),(p410,p483)],
  [(p607,p648),(p784,p967)],
  [(p154,p251),(p672,p705)],
  [(p125,p245),(p768,p904)],
  [(p552,p696),(p823,p935)],
  [(p81,p350),(p710,p969)],
  [(p175,p303),(p704,p832)],
  [(p216,p455),(p600,p839)],
  [(p37,p39),(p70,p71),(p101,p102)]]
theorem hard : HardOne (@project 2 1 false) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B210_5
namespace B210_24
private def p8 : Dom 2 1 false := ⟨8,by decide⟩
private def p9 : Dom 2 1 false := ⟨9,by decide⟩
private def p25 : Dom 2 1 false := ⟨25,by decide⟩
private def p32 : Dom 2 1 false := ⟨32,by decide⟩
private def p37 : Dom 2 1 false := ⟨37,by decide⟩
private def p39 : Dom 2 1 false := ⟨39,by decide⟩
private def p50 : Dom 2 1 false := ⟨50,by decide⟩
private def p53 : Dom 2 1 false := ⟨53,by decide⟩
private def p73 : Dom 2 1 false := ⟨73,by decide⟩
private def p88 : Dom 2 1 false := ⟨88,by decide⟩
private def p109 : Dom 2 1 false := ⟨109,by decide⟩
private def p125 : Dom 2 1 false := ⟨125,by decide⟩
private def p145 : Dom 2 1 false := ⟨145,by decide⟩
private def p152 : Dom 2 1 false := ⟨152,by decide⟩
private def p153 : Dom 2 1 false := ⟨153,by decide⟩
private def p160 : Dom 2 1 false := ⟨160,by decide⟩
private def p165 : Dom 2 1 false := ⟨165,by decide⟩
private def p175 : Dom 2 1 false := ⟨175,by decide⟩
private def p208 : Dom 2 1 false := ⟨208,by decide⟩
private def p214 : Dom 2 1 false := ⟨214,by decide⟩
private def p227 : Dom 2 1 false := ⟨227,by decide⟩
private def p229 : Dom 2 1 false := ⟨229,by decide⟩
private def p230 : Dom 2 1 false := ⟨230,by decide⟩
private def p259 : Dom 2 1 false := ⟨259,by decide⟩
private def p265 : Dom 2 1 false := ⟨265,by decide⟩
private def p272 : Dom 2 1 false := ⟨272,by decide⟩
private def p295 : Dom 2 1 false := ⟨295,by decide⟩
private def p303 : Dom 2 1 false := ⟨303,by decide⟩
private def p304 : Dom 2 1 false := ⟨304,by decide⟩
private def p312 : Dom 2 1 false := ⟨312,by decide⟩
private def p326 : Dom 2 1 false := ⟨326,by decide⟩
private def p327 : Dom 2 1 false := ⟨327,by decide⟩
private def p328 : Dom 2 1 false := ⟨328,by decide⟩
private def p358 : Dom 2 1 false := ⟨358,by decide⟩
private def p365 : Dom 2 1 false := ⟨365,by decide⟩
private def p385 : Dom 2 1 false := ⟨385,by decide⟩
private def p387 : Dom 2 1 false := ⟨387,by decide⟩
private def p392 : Dom 2 1 false := ⟨392,by decide⟩
private def p403 : Dom 2 1 false := ⟨403,by decide⟩
private def p409 : Dom 2 1 false := ⟨409,by decide⟩
private def p437 : Dom 2 1 false := ⟨437,by decide⟩
private def p439 : Dom 2 1 false := ⟨439,by decide⟩
private def p472 : Dom 2 1 false := ⟨472,by decide⟩
private def p488 : Dom 2 1 false := ⟨488,by decide⟩
private def p501 : Dom 2 1 false := ⟨501,by decide⟩
private def p504 : Dom 2 1 false := ⟨504,by decide⟩
private def p509 : Dom 2 1 false := ⟨509,by decide⟩
private def p513 : Dom 2 1 false := ⟨513,by decide⟩
private def p514 : Dom 2 1 false := ⟨514,by decide⟩
private def p515 : Dom 2 1 false := ⟨515,by decide⟩
private def p521 : Dom 2 1 false := ⟨521,by decide⟩
private def p522 : Dom 2 1 false := ⟨522,by decide⟩
private def p537 : Dom 2 1 false := ⟨537,by decide⟩
private def p557 : Dom 2 1 false := ⟨557,by decide⟩
private def p560 : Dom 2 1 false := ⟨560,by decide⟩
private def p573 : Dom 2 1 false := ⟨573,by decide⟩
private def p576 : Dom 2 1 false := ⟨576,by decide⟩
private def p584 : Dom 2 1 false := ⟨584,by decide⟩
private def p599 : Dom 2 1 false := ⟨599,by decide⟩
private def p601 : Dom 2 1 false := ⟨601,by decide⟩
private def p608 : Dom 2 1 false := ⟨608,by decide⟩
private def p613 : Dom 2 1 false := ⟨613,by decide⟩
private def p616 : Dom 2 1 false := ⟨616,by decide⟩
private def p622 : Dom 2 1 false := ⟨622,by decide⟩
private def p629 : Dom 2 1 false := ⟨629,by decide⟩
private def p637 : Dom 2 1 false := ⟨637,by decide⟩
private def p649 : Dom 2 1 false := ⟨649,by decide⟩
private def p658 : Dom 2 1 false := ⟨658,by decide⟩
private def p659 : Dom 2 1 false := ⟨659,by decide⟩
private def p665 : Dom 2 1 false := ⟨665,by decide⟩
private def p695 : Dom 2 1 false := ⟨695,by decide⟩
private def p720 : Dom 2 1 false := ⟨720,by decide⟩
private def p728 : Dom 2 1 false := ⟨728,by decide⟩
private def p735 : Dom 2 1 false := ⟨735,by decide⟩
private def p777 : Dom 2 1 false := ⟨777,by decide⟩
private def p794 : Dom 2 1 false := ⟨794,by decide⟩
private def p795 : Dom 2 1 false := ⟨795,by decide⟩
private def p807 : Dom 2 1 false := ⟨807,by decide⟩
private def p815 : Dom 2 1 false := ⟨815,by decide⟩
private def p818 : Dom 2 1 false := ⟨818,by decide⟩
private def p823 : Dom 2 1 false := ⟨823,by decide⟩
private def p824 : Dom 2 1 false := ⟨824,by decide⟩
private def p840 : Dom 2 1 false := ⟨840,by decide⟩
private def p846 : Dom 2 1 false := ⟨846,by decide⟩
private def p878 : Dom 2 1 false := ⟨878,by decide⟩
private def p899 : Dom 2 1 false := ⟨899,by decide⟩
private def p904 : Dom 2 1 false := ⟨904,by decide⟩
private def p906 : Dom 2 1 false := ⟨906,by decide⟩
private def p914 : Dom 2 1 false := ⟨914,by decide⟩
private def p915 : Dom 2 1 false := ⟨915,by decide⟩
private def p933 : Dom 2 1 false := ⟨933,by decide⟩
private def p951 : Dom 2 1 false := ⟨951,by decide⟩
private def p952 : Dom 2 1 false := ⟨952,by decide⟩
private def p960 : Dom 2 1 false := ⟨960,by decide⟩
private def p985 : Dom 2 1 false := ⟨985,by decide⟩
private def p991 : Dom 2 1 false := ⟨991,by decide⟩
private def p995 : Dom 2 1 false := ⟨995,by decide⟩
private def p997 : Dom 2 1 false := ⟨997,by decide⟩
private def p1021 : Dom 2 1 false := ⟨1021,by decide⟩
private def p1022 : Dom 2 1 false := ⟨1022,by decide⟩
private def blocks : List (Block (Dom 2 1 false)) := [
  [(p145,p439),(p573,p795)],
  [(p665,p720),(p807,p878)],
  [(p153,p303),(p584,p1022)],
  [(p9,p358),(p658,p1021)],
  [(p208,p304),(p728,p824)],
  [(p25,p259),(p557,p823)],
  [(p37,p125),(p513,p601)],
  [(p8,p165),(p794,p951)],
  [(p387,p403),(p899,p915)],
  [(p53,p437),(p649,p777)],
  [(p88,p385),(p537,p960)],
  [(p265,p409),(p515,p659)],
  [(p175,p295),(p514,p906)],
  [(p521,p629),(p933,p985)],
  [(p522,p695),(p815,p914)],
  [(p152,p229),(p392,p501)],
  [(p50,p227),(p818,p995)],
  [(p160,p208),(p560,p576)],
  [(p39,p312),(p599,p840)],
  [(p32,p53),(p616,p637)],
  [(p109,p214),(p326,p509)],
  [(p53,p488),(p613,p952)],
  [(p73,p472),(p735,p846)],
  [(p328,p504),(p608,p720)],
  [(p272,p327),(p904,p991)],
  [(p230,p365),(p622,p997)]]
theorem hard : HardOne (@project 2 1 false) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B210_24
end C03FiveFormal
