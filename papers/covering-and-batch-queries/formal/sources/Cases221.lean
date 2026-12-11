import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B221_5
private def p4 : Dom 2 2 true := ⟨4,by decide⟩
private def p9 : Dom 2 2 true := ⟨9,by decide⟩
private def p10 : Dom 2 2 true := ⟨10,by decide⟩
private def p11 : Dom 2 2 true := ⟨11,by decide⟩
private def p21 : Dom 2 2 true := ⟨21,by decide⟩
private def p24 : Dom 2 2 true := ⟨24,by decide⟩
private def p35 : Dom 2 2 true := ⟨35,by decide⟩
private def p36 : Dom 2 2 true := ⟨36,by decide⟩
private def p42 : Dom 2 2 true := ⟨42,by decide⟩
private def p52 : Dom 2 2 true := ⟨52,by decide⟩
private def p58 : Dom 2 2 true := ⟨58,by decide⟩
private def p61 : Dom 2 2 true := ⟨61,by decide⟩
private def p63 : Dom 2 2 true := ⟨63,by decide⟩
private def p83 : Dom 2 2 true := ⟨83,by decide⟩
private def p94 : Dom 2 2 true := ⟨94,by decide⟩
private def p100 : Dom 2 2 true := ⟨100,by decide⟩
private def p104 : Dom 2 2 true := ⟨104,by decide⟩
private def p119 : Dom 2 2 true := ⟨119,by decide⟩
private def p137 : Dom 2 2 true := ⟨137,by decide⟩
private def p151 : Dom 2 2 true := ⟨151,by decide⟩
private def p152 : Dom 2 2 true := ⟨152,by decide⟩
private def p180 : Dom 2 2 true := ⟨180,by decide⟩
private def p184 : Dom 2 2 true := ⟨184,by decide⟩
private def p191 : Dom 2 2 true := ⟨191,by decide⟩
private def p213 : Dom 2 2 true := ⟨213,by decide⟩
private def p216 : Dom 2 2 true := ⟨216,by decide⟩
private def p217 : Dom 2 2 true := ⟨217,by decide⟩
private def p235 : Dom 2 2 true := ⟨235,by decide⟩
private def p237 : Dom 2 2 true := ⟨237,by decide⟩
private def p263 : Dom 2 2 true := ⟨263,by decide⟩
private def p267 : Dom 2 2 true := ⟨267,by decide⟩
private def p294 : Dom 2 2 true := ⟨294,by decide⟩
private def p298 : Dom 2 2 true := ⟨298,by decide⟩
private def p308 : Dom 2 2 true := ⟨308,by decide⟩
private def p312 : Dom 2 2 true := ⟨312,by decide⟩
private def p325 : Dom 2 2 true := ⟨325,by decide⟩
private def p351 : Dom 2 2 true := ⟨351,by decide⟩
private def p359 : Dom 2 2 true := ⟨359,by decide⟩
private def p360 : Dom 2 2 true := ⟨360,by decide⟩
private def p376 : Dom 2 2 true := ⟨376,by decide⟩
private def p379 : Dom 2 2 true := ⟨379,by decide⟩
private def p388 : Dom 2 2 true := ⟨388,by decide⟩
private def p392 : Dom 2 2 true := ⟨392,by decide⟩
private def p393 : Dom 2 2 true := ⟨393,by decide⟩
private def p394 : Dom 2 2 true := ⟨394,by decide⟩
private def p438 : Dom 2 2 true := ⟨438,by decide⟩
private def p451 : Dom 2 2 true := ⟨451,by decide⟩
private def p467 : Dom 2 2 true := ⟨467,by decide⟩
private def p469 : Dom 2 2 true := ⟨469,by decide⟩
private def p473 : Dom 2 2 true := ⟨473,by decide⟩
private def p487 : Dom 2 2 true := ⟨487,by decide⟩
private def p491 : Dom 2 2 true := ⟨491,by decide⟩
private def p500 : Dom 2 2 true := ⟨500,by decide⟩
private def p516 : Dom 2 2 true := ⟨516,by decide⟩
private def p520 : Dom 2 2 true := ⟨520,by decide⟩
private def p552 : Dom 2 2 true := ⟨552,by decide⟩
private def p559 : Dom 2 2 true := ⟨559,by decide⟩
private def p570 : Dom 2 2 true := ⟨570,by decide⟩
private def p579 : Dom 2 2 true := ⟨579,by decide⟩
private def p597 : Dom 2 2 true := ⟨597,by decide⟩
private def p615 : Dom 2 2 true := ⟨615,by decide⟩
private def p616 : Dom 2 2 true := ⟨616,by decide⟩
private def p619 : Dom 2 2 true := ⟨619,by decide⟩
private def p646 : Dom 2 2 true := ⟨646,by decide⟩
private def p650 : Dom 2 2 true := ⟨650,by decide⟩
private def p660 : Dom 2 2 true := ⟨660,by decide⟩
private def p678 : Dom 2 2 true := ⟨678,by decide⟩
private def p691 : Dom 2 2 true := ⟨691,by decide⟩
private def p694 : Dom 2 2 true := ⟨694,by decide⟩
private def p713 : Dom 2 2 true := ⟨713,by decide⟩
private def p725 : Dom 2 2 true := ⟨725,by decide⟩
private def p738 : Dom 2 2 true := ⟨738,by decide⟩
private def p740 : Dom 2 2 true := ⟨740,by decide⟩
private def p743 : Dom 2 2 true := ⟨743,by decide⟩
private def p763 : Dom 2 2 true := ⟨763,by decide⟩
private def p776 : Dom 2 2 true := ⟨776,by decide⟩
private def p790 : Dom 2 2 true := ⟨790,by decide⟩
private def p794 : Dom 2 2 true := ⟨794,by decide⟩
private def p840 : Dom 2 2 true := ⟨840,by decide⟩
private def p852 : Dom 2 2 true := ⟨852,by decide⟩
private def p856 : Dom 2 2 true := ⟨856,by decide⟩
private def p871 : Dom 2 2 true := ⟨871,by decide⟩
private def p882 : Dom 2 2 true := ⟨882,by decide⟩
private def p884 : Dom 2 2 true := ⟨884,by decide⟩
private def p893 : Dom 2 2 true := ⟨893,by decide⟩
private def p903 : Dom 2 2 true := ⟨903,by decide⟩
private def p907 : Dom 2 2 true := ⟨907,by decide⟩
private def p917 : Dom 2 2 true := ⟨917,by decide⟩
private def p921 : Dom 2 2 true := ⟨921,by decide⟩
private def p932 : Dom 2 2 true := ⟨932,by decide⟩
private def p934 : Dom 2 2 true := ⟨934,by decide⟩
private def p948 : Dom 2 2 true := ⟨948,by decide⟩
private def p964 : Dom 2 2 true := ⟨964,by decide⟩
private def p968 : Dom 2 2 true := ⟨968,by decide⟩
private def p975 : Dom 2 2 true := ⟨975,by decide⟩
private def p981 : Dom 2 2 true := ⟨981,by decide⟩
private def p996 : Dom 2 2 true := ⟨996,by decide⟩
private def p1000 : Dom 2 2 true := ⟨1000,by decide⟩
private def p1003 : Dom 2 2 true := ⟨1003,by decide⟩
private def p1010 : Dom 2 2 true := ⟨1010,by decide⟩
private def p1015 : Dom 2 2 true := ⟨1015,by decide⟩
private def blocks : List (Block (Dom 2 2 true)) := [
  [(p151,p379),(p552,p964)],
  [(p388,p491),(p907,p996)],
  [(p216,p312),(p660,p884)],
  [(p100,p137),(p615,p650)],
  [(p438,p487),(p516,p597)],
  [(p294,p298),(p469,p473)],
  [(p263,p392),(p794,p917)],
  [(p35,p61),(p903,p921)],
  [(p42,p235),(p871,p934)],
  [(p52,p213),(p360,p393)],
  [(p104,p217),(p325,p500)],
  [(p776,p852),(p948,p1000)],
  [(p36,p180),(p856,p968)],
  [(p58,p359),(p694,p1003)],
  [(p351,p451),(p520,p660)],
  [(p11,p263),(p763,p1015)],
  [(p308,p376),(p932,p1000)],
  [(p119,p267),(p691,p975)],
  [(p94,p184),(p559,p713)],
  [(p184,p394),(p743,p981)],
  [(p21,p392),(p725,p840)],
  [(p24,p63),(p152,p191)],
  [(p83,p325),(p740,p1010)],
  [(p237,p467),(p579,p893)],
  [(p9,p10),(p616,p619)],
  [(p646,p738),(p790,p882)],
  [(p4,p152),(p570,p678)]]
theorem hard : HardOne (@project 2 2 true) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B221_5
namespace B221_24
private def p20 : Dom 2 2 true := ⟨20,by decide⟩
private def p21 : Dom 2 2 true := ⟨21,by decide⟩
private def p24 : Dom 2 2 true := ⟨24,by decide⟩
private def p33 : Dom 2 2 true := ⟨33,by decide⟩
private def p45 : Dom 2 2 true := ⟨45,by decide⟩
private def p61 : Dom 2 2 true := ⟨61,by decide⟩
private def p69 : Dom 2 2 true := ⟨69,by decide⟩
private def p82 : Dom 2 2 true := ⟨82,by decide⟩
private def p95 : Dom 2 2 true := ⟨95,by decide⟩
private def p125 : Dom 2 2 true := ⟨125,by decide⟩
private def p132 : Dom 2 2 true := ⟨132,by decide⟩
private def p153 : Dom 2 2 true := ⟨153,by decide⟩
private def p200 : Dom 2 2 true := ⟨200,by decide⟩
private def p206 : Dom 2 2 true := ⟨206,by decide⟩
private def p254 : Dom 2 2 true := ⟨254,by decide⟩
private def p262 : Dom 2 2 true := ⟨262,by decide⟩
private def p264 : Dom 2 2 true := ⟨264,by decide⟩
private def p276 : Dom 2 2 true := ⟨276,by decide⟩
private def p280 : Dom 2 2 true := ⟨280,by decide⟩
private def p282 : Dom 2 2 true := ⟨282,by decide⟩
private def p303 : Dom 2 2 true := ⟨303,by decide⟩
private def p317 : Dom 2 2 true := ⟨317,by decide⟩
private def p334 : Dom 2 2 true := ⟨334,by decide⟩
private def p341 : Dom 2 2 true := ⟨341,by decide⟩
private def p344 : Dom 2 2 true := ⟨344,by decide⟩
private def p372 : Dom 2 2 true := ⟨372,by decide⟩
private def p392 : Dom 2 2 true := ⟨392,by decide⟩
private def p395 : Dom 2 2 true := ⟨395,by decide⟩
private def p404 : Dom 2 2 true := ⟨404,by decide⟩
private def p407 : Dom 2 2 true := ⟨407,by decide⟩
private def p409 : Dom 2 2 true := ⟨409,by decide⟩
private def p417 : Dom 2 2 true := ⟨417,by decide⟩
private def p419 : Dom 2 2 true := ⟨419,by decide⟩
private def p420 : Dom 2 2 true := ⟨420,by decide⟩
private def p429 : Dom 2 2 true := ⟨429,by decide⟩
private def p445 : Dom 2 2 true := ⟨445,by decide⟩
private def p452 : Dom 2 2 true := ⟨452,by decide⟩
private def p453 : Dom 2 2 true := ⟨453,by decide⟩
private def p481 : Dom 2 2 true := ⟨481,by decide⟩
private def p482 : Dom 2 2 true := ⟨482,by decide⟩
private def p493 : Dom 2 2 true := ⟨493,by decide⟩
private def p510 : Dom 2 2 true := ⟨510,by decide⟩
private def p516 : Dom 2 2 true := ⟨516,by decide⟩
private def p517 : Dom 2 2 true := ⟨517,by decide⟩
private def p518 : Dom 2 2 true := ⟨518,by decide⟩
private def p521 : Dom 2 2 true := ⟨521,by decide⟩
private def p534 : Dom 2 2 true := ⟨534,by decide⟩
private def p536 : Dom 2 2 true := ⟨536,by decide⟩
private def p557 : Dom 2 2 true := ⟨557,by decide⟩
private def p559 : Dom 2 2 true := ⟨559,by decide⟩
private def p596 : Dom 2 2 true := ⟨596,by decide⟩
private def p600 : Dom 2 2 true := ⟨600,by decide⟩
private def p601 : Dom 2 2 true := ⟨601,by decide⟩
private def p621 : Dom 2 2 true := ⟨621,by decide⟩
private def p650 : Dom 2 2 true := ⟨650,by decide⟩
private def p660 : Dom 2 2 true := ⟨660,by decide⟩
private def p663 : Dom 2 2 true := ⟨663,by decide⟩
private def p664 : Dom 2 2 true := ⟨664,by decide⟩
private def p682 : Dom 2 2 true := ⟨682,by decide⟩
private def p685 : Dom 2 2 true := ⟨685,by decide⟩
private def p712 : Dom 2 2 true := ⟨712,by decide⟩
private def p713 : Dom 2 2 true := ⟨713,by decide⟩
private def p729 : Dom 2 2 true := ⟨729,by decide⟩
private def p740 : Dom 2 2 true := ⟨740,by decide⟩
private def p749 : Dom 2 2 true := ⟨749,by decide⟩
private def p754 : Dom 2 2 true := ⟨754,by decide⟩
private def p765 : Dom 2 2 true := ⟨765,by decide⟩
private def p766 : Dom 2 2 true := ⟨766,by decide⟩
private def p774 : Dom 2 2 true := ⟨774,by decide⟩
private def p778 : Dom 2 2 true := ⟨778,by decide⟩
private def p788 : Dom 2 2 true := ⟨788,by decide⟩
private def p789 : Dom 2 2 true := ⟨789,by decide⟩
private def p791 : Dom 2 2 true := ⟨791,by decide⟩
private def p793 : Dom 2 2 true := ⟨793,by decide⟩
private def p801 : Dom 2 2 true := ⟨801,by decide⟩
private def p834 : Dom 2 2 true := ⟨834,by decide⟩
private def p836 : Dom 2 2 true := ⟨836,by decide⟩
private def p841 : Dom 2 2 true := ⟨841,by decide⟩
private def p862 : Dom 2 2 true := ⟨862,by decide⟩
private def p894 : Dom 2 2 true := ⟨894,by decide⟩
private def p901 : Dom 2 2 true := ⟨901,by decide⟩
private def p904 : Dom 2 2 true := ⟨904,by decide⟩
private def p919 : Dom 2 2 true := ⟨919,by decide⟩
private def p945 : Dom 2 2 true := ⟨945,by decide⟩
private def p954 : Dom 2 2 true := ⟨954,by decide⟩
private def p964 : Dom 2 2 true := ⟨964,by decide⟩
private def p965 : Dom 2 2 true := ⟨965,by decide⟩
private def p975 : Dom 2 2 true := ⟨975,by decide⟩
private def p978 : Dom 2 2 true := ⟨978,by decide⟩
private def p980 : Dom 2 2 true := ⟨980,by decide⟩
private def p981 : Dom 2 2 true := ⟨981,by decide⟩
private def p984 : Dom 2 2 true := ⟨984,by decide⟩
private def p985 : Dom 2 2 true := ⟨985,by decide⟩
private def p993 : Dom 2 2 true := ⟨993,by decide⟩
private def p994 : Dom 2 2 true := ⟨994,by decide⟩
private def p1009 : Dom 2 2 true := ⟨1009,by decide⟩
private def p1015 : Dom 2 2 true := ⟨1015,by decide⟩
private def p1021 : Dom 2 2 true := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 2 2 true)) := [
  [(p404,p452),(p901,p981)],
  [(p341,p395),(p841,p919)],
  [(p516,p664),(p836,p984)],
  [(p21,p132),(p601,p712)],
  [(p264,p510),(p894,p904)],
  [(p276,p344),(p536,p596)],
  [(p282,p482),(p793,p993)],
  [(p125,p452),(p685,p788)],
  [(p24,p200),(p801,p1009)],
  [(p20,p317),(p765,p980)],
  [(p33,p45),(p417,p429)],
  [(p206,p409),(p521,p862)],
  [(p69,p445),(p517,p1021)],
  [(p557,p754),(p774,p985)],
  [(p153,p481),(p682,p978)],
  [(p559,p660),(p778,p945)],
  [(p407,p420),(p964,p1015)],
  [(p254,p453),(p729,p994)],
  [(p303,p419),(p518,p650)],
  [(p317,p392),(p600,p749)],
  [(p69,p493),(p621,p965)],
  [(p663,p766),(p791,p894)],
  [(p95,p372),(p740,p975)],
  [(p61,p334),(p713,p954)],
  [(p82,p262),(p534,p834)],
  [(p153,p280),(p660,p789)]]
theorem hard : HardOne (@project 2 2 true) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B221_24
end C03FiveFormal
