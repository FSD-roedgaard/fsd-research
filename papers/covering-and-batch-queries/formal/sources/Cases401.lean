import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B401_3
private def p35 : Dom 4 0 true := ⟨35,by decide⟩
private def p41 : Dom 4 0 true := ⟨41,by decide⟩
private def p43 : Dom 4 0 true := ⟨43,by decide⟩
private def p55 : Dom 4 0 true := ⟨55,by decide⟩
private def p66 : Dom 4 0 true := ⟨66,by decide⟩
private def p67 : Dom 4 0 true := ⟨67,by decide⟩
private def p71 : Dom 4 0 true := ⟨71,by decide⟩
private def p75 : Dom 4 0 true := ⟨75,by decide⟩
private def p82 : Dom 4 0 true := ⟨82,by decide⟩
private def p102 : Dom 4 0 true := ⟨102,by decide⟩
private def p117 : Dom 4 0 true := ⟨117,by decide⟩
private def p118 : Dom 4 0 true := ⟨118,by decide⟩
private def p125 : Dom 4 0 true := ⟨125,by decide⟩
private def p134 : Dom 4 0 true := ⟨134,by decide⟩
private def p143 : Dom 4 0 true := ⟨143,by decide⟩
private def p158 : Dom 4 0 true := ⟨158,by decide⟩
private def p161 : Dom 4 0 true := ⟨161,by decide⟩
private def p163 : Dom 4 0 true := ⟨163,by decide⟩
private def p188 : Dom 4 0 true := ⟨188,by decide⟩
private def p197 : Dom 4 0 true := ⟨197,by decide⟩
private def p220 : Dom 4 0 true := ⟨220,by decide⟩
private def p234 : Dom 4 0 true := ⟨234,by decide⟩
private def p239 : Dom 4 0 true := ⟨239,by decide⟩
private def p244 : Dom 4 0 true := ⟨244,by decide⟩
private def p268 : Dom 4 0 true := ⟨268,by decide⟩
private def p269 : Dom 4 0 true := ⟨269,by decide⟩
private def p281 : Dom 4 0 true := ⟨281,by decide⟩
private def p285 : Dom 4 0 true := ⟨285,by decide⟩
private def p293 : Dom 4 0 true := ⟨293,by decide⟩
private def p298 : Dom 4 0 true := ⟨298,by decide⟩
private def p305 : Dom 4 0 true := ⟨305,by decide⟩
private def p307 : Dom 4 0 true := ⟨307,by decide⟩
private def p312 : Dom 4 0 true := ⟨312,by decide⟩
private def p314 : Dom 4 0 true := ⟨314,by decide⟩
private def p316 : Dom 4 0 true := ⟨316,by decide⟩
private def p344 : Dom 4 0 true := ⟨344,by decide⟩
private def p345 : Dom 4 0 true := ⟨345,by decide⟩
private def p369 : Dom 4 0 true := ⟨369,by decide⟩
private def p379 : Dom 4 0 true := ⟨379,by decide⟩
private def p407 : Dom 4 0 true := ⟨407,by decide⟩
private def p408 : Dom 4 0 true := ⟨408,by decide⟩
private def p411 : Dom 4 0 true := ⟨411,by decide⟩
private def p420 : Dom 4 0 true := ⟨420,by decide⟩
private def p426 : Dom 4 0 true := ⟨426,by decide⟩
private def p431 : Dom 4 0 true := ⟨431,by decide⟩
private def p433 : Dom 4 0 true := ⟨433,by decide⟩
private def p447 : Dom 4 0 true := ⟨447,by decide⟩
private def p473 : Dom 4 0 true := ⟨473,by decide⟩
private def p482 : Dom 4 0 true := ⟨482,by decide⟩
private def p494 : Dom 4 0 true := ⟨494,by decide⟩
private def p497 : Dom 4 0 true := ⟨497,by decide⟩
private def p510 : Dom 4 0 true := ⟨510,by decide⟩
private def p561 : Dom 4 0 true := ⟨561,by decide⟩
private def p565 : Dom 4 0 true := ⟨565,by decide⟩
private def p571 : Dom 4 0 true := ⟨571,by decide⟩
private def p573 : Dom 4 0 true := ⟨573,by decide⟩
private def p591 : Dom 4 0 true := ⟨591,by decide⟩
private def p595 : Dom 4 0 true := ⟨595,by decide⟩
private def p602 : Dom 4 0 true := ⟨602,by decide⟩
private def p613 : Dom 4 0 true := ⟨613,by decide⟩
private def p621 : Dom 4 0 true := ⟨621,by decide⟩
private def p625 : Dom 4 0 true := ⟨625,by decide⟩
private def p626 : Dom 4 0 true := ⟨626,by decide⟩
private def p645 : Dom 4 0 true := ⟨645,by decide⟩
private def p646 : Dom 4 0 true := ⟨646,by decide⟩
private def p654 : Dom 4 0 true := ⟨654,by decide⟩
private def p660 : Dom 4 0 true := ⟨660,by decide⟩
private def p670 : Dom 4 0 true := ⟨670,by decide⟩
private def p678 : Dom 4 0 true := ⟨678,by decide⟩
private def p689 : Dom 4 0 true := ⟨689,by decide⟩
private def p691 : Dom 4 0 true := ⟨691,by decide⟩
private def p694 : Dom 4 0 true := ⟨694,by decide⟩
private def p709 : Dom 4 0 true := ⟨709,by decide⟩
private def p730 : Dom 4 0 true := ⟨730,by decide⟩
private def p754 : Dom 4 0 true := ⟨754,by decide⟩
private def p761 : Dom 4 0 true := ⟨761,by decide⟩
private def p780 : Dom 4 0 true := ⟨780,by decide⟩
private def p783 : Dom 4 0 true := ⟨783,by decide⟩
private def p795 : Dom 4 0 true := ⟨795,by decide⟩
private def p797 : Dom 4 0 true := ⟨797,by decide⟩
private def p798 : Dom 4 0 true := ⟨798,by decide⟩
private def p810 : Dom 4 0 true := ⟨810,by decide⟩
private def p828 : Dom 4 0 true := ⟨828,by decide⟩
private def p834 : Dom 4 0 true := ⟨834,by decide⟩
private def p840 : Dom 4 0 true := ⟨840,by decide⟩
private def p841 : Dom 4 0 true := ⟨841,by decide⟩
private def p844 : Dom 4 0 true := ⟨844,by decide⟩
private def p851 : Dom 4 0 true := ⟨851,by decide⟩
private def p854 : Dom 4 0 true := ⟨854,by decide⟩
private def p855 : Dom 4 0 true := ⟨855,by decide⟩
private def p860 : Dom 4 0 true := ⟨860,by decide⟩
private def p861 : Dom 4 0 true := ⟨861,by decide⟩
private def p866 : Dom 4 0 true := ⟨866,by decide⟩
private def p870 : Dom 4 0 true := ⟨870,by decide⟩
private def p875 : Dom 4 0 true := ⟨875,by decide⟩
private def p904 : Dom 4 0 true := ⟨904,by decide⟩
private def p905 : Dom 4 0 true := ⟨905,by decide⟩
private def p916 : Dom 4 0 true := ⟨916,by decide⟩
private def p918 : Dom 4 0 true := ⟨918,by decide⟩
private def p919 : Dom 4 0 true := ⟨919,by decide⟩
private def p920 : Dom 4 0 true := ⟨920,by decide⟩
private def p932 : Dom 4 0 true := ⟨932,by decide⟩
private def p959 : Dom 4 0 true := ⟨959,by decide⟩
private def p962 : Dom 4 0 true := ⟨962,by decide⟩
private def p969 : Dom 4 0 true := ⟨969,by decide⟩
private def p980 : Dom 4 0 true := ⟨980,by decide⟩
private def p981 : Dom 4 0 true := ⟨981,by decide⟩
private def p984 : Dom 4 0 true := ⟨984,by decide⟩
private def p991 : Dom 4 0 true := ⟨991,by decide⟩
private def p1009 : Dom 4 0 true := ⟨1009,by decide⟩
private def blocks : List (Block (Dom 4 0 true)) := [
  [(p234,p305),(p595,p904)],
  [(p75,p158),(p268,p473)],
  [(p163,p379),(p645,p861)],
  [(p369,p494),(p602,p709)],
  [(p117,p408),(p646,p875)],
  [(p35,p293),(p591,p841)],
  [(p55,p269),(p621,p855)],
  [(p298,p510),(p844,p920)],
  [(p118,p420),(p654,p860)],
  [(p670,p694),(p919,p959)],
  [(p102,p125),(p426,p433)],
  [(p447,p497),(p797,p851)],
  [(p82,p316),(p689,p991)],
  [(p67,p134),(p780,p969)],
  [(p220,p312),(p626,p918)],
  [(p188,p431),(p625,p866)],
  [(p783,p810),(p980,p1009)],
  [(p345,p411),(p870,p932)],
  [(p41,p66),(p307,p344)],
  [(p561,p613),(p678,p754)],
  [(p244,p281),(p565,p984)],
  [(p43,p161),(p840,p962)],
  [(p71,p239),(p828,p916)],
  [(p573,p761),(p795,p991)],
  [(p798,p834),(p905,p981)],
  [(p285,p314),(p660,p691)],
  [(p143,p482),(p571,p854)],
  [(p197,p407),(p730,p904)]]
theorem hard : HardOne (@project 4 0 true) (query 3) := by
  apply check_hard _ _ blocks <;> decide
end B401_3
namespace B401_21
private def p57 : Dom 4 0 true := ⟨57,by decide⟩
private def p66 : Dom 4 0 true := ⟨66,by decide⟩
private def p67 : Dom 4 0 true := ⟨67,by decide⟩
private def p82 : Dom 4 0 true := ⟨82,by decide⟩
private def p86 : Dom 4 0 true := ⟨86,by decide⟩
private def p90 : Dom 4 0 true := ⟨90,by decide⟩
private def p98 : Dom 4 0 true := ⟨98,by decide⟩
private def p114 : Dom 4 0 true := ⟨114,by decide⟩
private def p118 : Dom 4 0 true := ⟨118,by decide⟩
private def p143 : Dom 4 0 true := ⟨143,by decide⟩
private def p158 : Dom 4 0 true := ⟨158,by decide⟩
private def p159 : Dom 4 0 true := ⟨159,by decide⟩
private def p169 : Dom 4 0 true := ⟨169,by decide⟩
private def p185 : Dom 4 0 true := ⟨185,by decide⟩
private def p187 : Dom 4 0 true := ⟨187,by decide⟩
private def p188 : Dom 4 0 true := ⟨188,by decide⟩
private def p195 : Dom 4 0 true := ⟨195,by decide⟩
private def p196 : Dom 4 0 true := ⟨196,by decide⟩
private def p218 : Dom 4 0 true := ⟨218,by decide⟩
private def p221 : Dom 4 0 true := ⟨221,by decide⟩
private def p228 : Dom 4 0 true := ⟨228,by decide⟩
private def p234 : Dom 4 0 true := ⟨234,by decide⟩
private def p239 : Dom 4 0 true := ⟨239,by decide⟩
private def p252 : Dom 4 0 true := ⟨252,by decide⟩
private def p267 : Dom 4 0 true := ⟨267,by decide⟩
private def p268 : Dom 4 0 true := ⟨268,by decide⟩
private def p281 : Dom 4 0 true := ⟨281,by decide⟩
private def p283 : Dom 4 0 true := ⟨283,by decide⟩
private def p285 : Dom 4 0 true := ⟨285,by decide⟩
private def p287 : Dom 4 0 true := ⟨287,by decide⟩
private def p289 : Dom 4 0 true := ⟨289,by decide⟩
private def p293 : Dom 4 0 true := ⟨293,by decide⟩
private def p312 : Dom 4 0 true := ⟨312,by decide⟩
private def p327 : Dom 4 0 true := ⟨327,by decide⟩
private def p332 : Dom 4 0 true := ⟨332,by decide⟩
private def p333 : Dom 4 0 true := ⟨333,by decide⟩
private def p339 : Dom 4 0 true := ⟨339,by decide⟩
private def p344 : Dom 4 0 true := ⟨344,by decide⟩
private def p345 : Dom 4 0 true := ⟨345,by decide⟩
private def p379 : Dom 4 0 true := ⟨379,by decide⟩
private def p395 : Dom 4 0 true := ⟨395,by decide⟩
private def p405 : Dom 4 0 true := ⟨405,by decide⟩
private def p406 : Dom 4 0 true := ⟨406,by decide⟩
private def p409 : Dom 4 0 true := ⟨409,by decide⟩
private def p410 : Dom 4 0 true := ⟨410,by decide⟩
private def p422 : Dom 4 0 true := ⟨422,by decide⟩
private def p451 : Dom 4 0 true := ⟨451,by decide⟩
private def p463 : Dom 4 0 true := ⟨463,by decide⟩
private def p472 : Dom 4 0 true := ⟨472,by decide⟩
private def p473 : Dom 4 0 true := ⟨473,by decide⟩
private def p493 : Dom 4 0 true := ⟨493,by decide⟩
private def p494 : Dom 4 0 true := ⟨494,by decide⟩
private def p549 : Dom 4 0 true := ⟨549,by decide⟩
private def p561 : Dom 4 0 true := ⟨561,by decide⟩
private def p586 : Dom 4 0 true := ⟨586,by decide⟩
private def p590 : Dom 4 0 true := ⟨590,by decide⟩
private def p602 : Dom 4 0 true := ⟨602,by decide⟩
private def p603 : Dom 4 0 true := ⟨603,by decide⟩
private def p637 : Dom 4 0 true := ⟨637,by decide⟩
private def p638 : Dom 4 0 true := ⟨638,by decide⟩
private def p646 : Dom 4 0 true := ⟨646,by decide⟩
private def p647 : Dom 4 0 true := ⟨647,by decide⟩
private def p652 : Dom 4 0 true := ⟨652,by decide⟩
private def p654 : Dom 4 0 true := ⟨654,by decide⟩
private def p670 : Dom 4 0 true := ⟨670,by decide⟩
private def p678 : Dom 4 0 true := ⟨678,by decide⟩
private def p684 : Dom 4 0 true := ⟨684,by decide⟩
private def p707 : Dom 4 0 true := ⟨707,by decide⟩
private def p730 : Dom 4 0 true := ⟨730,by decide⟩
private def p731 : Dom 4 0 true := ⟨731,by decide⟩
private def p740 : Dom 4 0 true := ⟨740,by decide⟩
private def p745 : Dom 4 0 true := ⟨745,by decide⟩
private def p748 : Dom 4 0 true := ⟨748,by decide⟩
private def p761 : Dom 4 0 true := ⟨761,by decide⟩
private def p764 : Dom 4 0 true := ⟨764,by decide⟩
private def p777 : Dom 4 0 true := ⟨777,by decide⟩
private def p781 : Dom 4 0 true := ⟨781,by decide⟩
private def p793 : Dom 4 0 true := ⟨793,by decide⟩
private def p794 : Dom 4 0 true := ⟨794,by decide⟩
private def p795 : Dom 4 0 true := ⟨795,by decide⟩
private def p796 : Dom 4 0 true := ⟨796,by decide⟩
private def p797 : Dom 4 0 true := ⟨797,by decide⟩
private def p799 : Dom 4 0 true := ⟨799,by decide⟩
private def p805 : Dom 4 0 true := ⟨805,by decide⟩
private def p823 : Dom 4 0 true := ⟨823,by decide⟩
private def p834 : Dom 4 0 true := ⟨834,by decide⟩
private def p839 : Dom 4 0 true := ⟨839,by decide⟩
private def p845 : Dom 4 0 true := ⟨845,by decide⟩
private def p882 : Dom 4 0 true := ⟨882,by decide⟩
private def p891 : Dom 4 0 true := ⟨891,by decide⟩
private def p904 : Dom 4 0 true := ⟨904,by decide⟩
private def p905 : Dom 4 0 true := ⟨905,by decide⟩
private def p919 : Dom 4 0 true := ⟨919,by decide⟩
private def p952 : Dom 4 0 true := ⟨952,by decide⟩
private def p954 : Dom 4 0 true := ⟨954,by decide⟩
private def p962 : Dom 4 0 true := ⟨962,by decide⟩
private def p963 : Dom 4 0 true := ⟨963,by decide⟩
private def p964 : Dom 4 0 true := ⟨964,by decide⟩
private def p969 : Dom 4 0 true := ⟨969,by decide⟩
private def p985 : Dom 4 0 true := ⟨985,by decide⟩
private def p990 : Dom 4 0 true := ⟨990,by decide⟩
private def p999 : Dom 4 0 true := ⟨999,by decide⟩
private def p1003 : Dom 4 0 true := ⟨1003,by decide⟩
private def p1015 : Dom 4 0 true := ⟨1015,by decide⟩
private def p1022 : Dom 4 0 true := ⟨1022,by decide⟩
private def blocks : List (Block (Dom 4 0 true)) := [
  [(p410,p463),(p919,p962)],
  [(p221,p327),(p646,p796)],
  [(p158,p473),(p590,p777)],
  [(p67,p159),(p603,p647)],
  [(p82,p143),(p793,p964)],
  [(p333,p472),(p797,p904)],
  [(p86,p339),(p652,p905)],
  [(p66,p118),(p586,p638)],
  [(p187,p312),(p602,p985)],
  [(p90,p406),(p745,p805)],
  [(p169,p422),(p637,p882)],
  [(p268,p281),(p1003,p1022)],
  [(p188,p228),(p794,p834)],
  [(p344,p405),(p561,p764)],
  [(p234,p287),(p654,p891)],
  [(p114,p285),(p684,p963)],
  [(p196,p293),(p678,p839)],
  [(p159,p332),(p670,p845)],
  [(p395,p409),(p781,p799)],
  [(p267,p283),(p999,p1015)],
  [(p252,p494),(p731,p969)],
  [(p98,p218),(p379,p451)],
  [(p185,p493),(p748,p952)],
  [(p195,p283),(p707,p795)],
  [(p549,p740),(p799,p990)],
  [(p57,p345),(p730,p954)],
  [(p239,p289),(p761,p823)]]
theorem hard : HardOne (@project 4 0 true) (query 21) := by
  apply check_hard _ _ blocks <;> decide
end B401_21
end C03FiveFormal
