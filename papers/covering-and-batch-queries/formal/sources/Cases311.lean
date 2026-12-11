import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B311_9
private def p15 : Dom 3 1 true := ⟨15,by decide⟩
private def p25 : Dom 3 1 true := ⟨25,by decide⟩
private def p72 : Dom 3 1 true := ⟨72,by decide⟩
private def p82 : Dom 3 1 true := ⟨82,by decide⟩
private def p86 : Dom 3 1 true := ⟨86,by decide⟩
private def p87 : Dom 3 1 true := ⟨87,by decide⟩
private def p113 : Dom 3 1 true := ⟨113,by decide⟩
private def p123 : Dom 3 1 true := ⟨123,by decide⟩
private def p133 : Dom 3 1 true := ⟨133,by decide⟩
private def p136 : Dom 3 1 true := ⟨136,by decide⟩
private def p148 : Dom 3 1 true := ⟨148,by decide⟩
private def p150 : Dom 3 1 true := ⟨150,by decide⟩
private def p152 : Dom 3 1 true := ⟨152,by decide⟩
private def p153 : Dom 3 1 true := ⟨153,by decide⟩
private def p155 : Dom 3 1 true := ⟨155,by decide⟩
private def p163 : Dom 3 1 true := ⟨163,by decide⟩
private def p166 : Dom 3 1 true := ⟨166,by decide⟩
private def p170 : Dom 3 1 true := ⟨170,by decide⟩
private def p173 : Dom 3 1 true := ⟨173,by decide⟩
private def p175 : Dom 3 1 true := ⟨175,by decide⟩
private def p189 : Dom 3 1 true := ⟨189,by decide⟩
private def p197 : Dom 3 1 true := ⟨197,by decide⟩
private def p211 : Dom 3 1 true := ⟨211,by decide⟩
private def p228 : Dom 3 1 true := ⟨228,by decide⟩
private def p231 : Dom 3 1 true := ⟨231,by decide⟩
private def p237 : Dom 3 1 true := ⟨237,by decide⟩
private def p248 : Dom 3 1 true := ⟨248,by decide⟩
private def p254 : Dom 3 1 true := ⟨254,by decide⟩
private def p265 : Dom 3 1 true := ⟨265,by decide⟩
private def p268 : Dom 3 1 true := ⟨268,by decide⟩
private def p269 : Dom 3 1 true := ⟨269,by decide⟩
private def p284 : Dom 3 1 true := ⟨284,by decide⟩
private def p291 : Dom 3 1 true := ⟨291,by decide⟩
private def p296 : Dom 3 1 true := ⟨296,by decide⟩
private def p302 : Dom 3 1 true := ⟨302,by decide⟩
private def p328 : Dom 3 1 true := ⟨328,by decide⟩
private def p338 : Dom 3 1 true := ⟨338,by decide⟩
private def p363 : Dom 3 1 true := ⟨363,by decide⟩
private def p373 : Dom 3 1 true := ⟨373,by decide⟩
private def p390 : Dom 3 1 true := ⟨390,by decide⟩
private def p395 : Dom 3 1 true := ⟨395,by decide⟩
private def p405 : Dom 3 1 true := ⟨405,by decide⟩
private def p429 : Dom 3 1 true := ⟨429,by decide⟩
private def p451 : Dom 3 1 true := ⟨451,by decide⟩
private def p452 : Dom 3 1 true := ⟨452,by decide⟩
private def p484 : Dom 3 1 true := ⟨484,by decide⟩
private def p488 : Dom 3 1 true := ⟨488,by decide⟩
private def p491 : Dom 3 1 true := ⟨491,by decide⟩
private def p494 : Dom 3 1 true := ⟨494,by decide⟩
private def p497 : Dom 3 1 true := ⟨497,by decide⟩
private def p498 : Dom 3 1 true := ⟨498,by decide⟩
private def p503 : Dom 3 1 true := ⟨503,by decide⟩
private def p520 : Dom 3 1 true := ⟨520,by decide⟩
private def p521 : Dom 3 1 true := ⟨521,by decide⟩
private def p523 : Dom 3 1 true := ⟨523,by decide⟩
private def p524 : Dom 3 1 true := ⟨524,by decide⟩
private def p527 : Dom 3 1 true := ⟨527,by decide⟩
private def p549 : Dom 3 1 true := ⟨549,by decide⟩
private def p558 : Dom 3 1 true := ⟨558,by decide⟩
private def p570 : Dom 3 1 true := ⟨570,by decide⟩
private def p572 : Dom 3 1 true := ⟨572,by decide⟩
private def p579 : Dom 3 1 true := ⟨579,by decide⟩
private def p588 : Dom 3 1 true := ⟨588,by decide⟩
private def p619 : Dom 3 1 true := ⟨619,by decide⟩
private def p625 : Dom 3 1 true := ⟨625,by decide⟩
private def p626 : Dom 3 1 true := ⟨626,by decide⟩
private def p629 : Dom 3 1 true := ⟨629,by decide⟩
private def p632 : Dom 3 1 true := ⟨632,by decide⟩
private def p645 : Dom 3 1 true := ⟨645,by decide⟩
private def p666 : Dom 3 1 true := ⟨666,by decide⟩
private def p673 : Dom 3 1 true := ⟨673,by decide⟩
private def p703 : Dom 3 1 true := ⟨703,by decide⟩
private def p707 : Dom 3 1 true := ⟨707,by decide⟩
private def p718 : Dom 3 1 true := ⟨718,by decide⟩
private def p734 : Dom 3 1 true := ⟨734,by decide⟩
private def p737 : Dom 3 1 true := ⟨737,by decide⟩
private def p740 : Dom 3 1 true := ⟨740,by decide⟩
private def p744 : Dom 3 1 true := ⟨744,by decide⟩
private def p753 : Dom 3 1 true := ⟨753,by decide⟩
private def p759 : Dom 3 1 true := ⟨759,by decide⟩
private def p778 : Dom 3 1 true := ⟨778,by decide⟩
private def p780 : Dom 3 1 true := ⟨780,by decide⟩
private def p793 : Dom 3 1 true := ⟨793,by decide⟩
private def p799 : Dom 3 1 true := ⟨799,by decide⟩
private def p834 : Dom 3 1 true := ⟨834,by decide⟩
private def p840 : Dom 3 1 true := ⟨840,by decide⟩
private def p841 : Dom 3 1 true := ⟨841,by decide⟩
private def p844 : Dom 3 1 true := ⟨844,by decide⟩
private def p857 : Dom 3 1 true := ⟨857,by decide⟩
private def p860 : Dom 3 1 true := ⟨860,by decide⟩
private def p885 : Dom 3 1 true := ⟨885,by decide⟩
private def p891 : Dom 3 1 true := ⟨891,by decide⟩
private def p905 : Dom 3 1 true := ⟨905,by decide⟩
private def p931 : Dom 3 1 true := ⟨931,by decide⟩
private def p932 : Dom 3 1 true := ⟨932,by decide⟩
private def p934 : Dom 3 1 true := ⟨934,by decide⟩
private def p938 : Dom 3 1 true := ⟨938,by decide⟩
private def p943 : Dom 3 1 true := ⟨943,by decide⟩
private def p945 : Dom 3 1 true := ⟨945,by decide⟩
private def p957 : Dom 3 1 true := ⟨957,by decide⟩
private def p962 : Dom 3 1 true := ⟨962,by decide⟩
private def p975 : Dom 3 1 true := ⟨975,by decide⟩
private def p994 : Dom 3 1 true := ⟨994,by decide⟩
private def p999 : Dom 3 1 true := ⟨999,by decide⟩
private def p1000 : Dom 3 1 true := ⟨1000,by decide⟩
private def p1009 : Dom 3 1 true := ⟨1009,by decide⟩
private def p1012 : Dom 3 1 true := ⟨1012,by decide⟩
private def blocks : List (Block (Dom 3 1 true)) := [
  [(p629,p718),(p860,p999)],
  [(p25,p150),(p632,p759)],
  [(p155,p291),(p707,p891)],
  [(p211,p373),(p521,p943)],
  [(p268,p484),(p857,p945)],
  [(p363,p390),(p588,p673)],
  [(p123,p302),(p753,p932)],
  [(p737,p740),(p841,p844)],
  [(p237,p265),(p524,p1000)],
  [(p15,p175),(p338,p498)],
  [(p166,p170),(p934,p938)],
  [(p231,p497),(p527,p793)],
  [(p284,p296),(p905,p957)],
  [(p133,p189),(p405,p429)],
  [(p113,p148),(p269,p488)],
  [(p328,p503),(p549,p666)],
  [(p520,p570),(p579,p625)],
  [(p152,p248),(p395,p491)],
  [(p228,p451),(p744,p975)],
  [(p619,p645),(p799,p1009)],
  [(p72,p163),(p840,p931)],
  [(p150,p291),(p703,p778)],
  [(p572,p626),(p780,p834)],
  [(p86,p452),(p734,p844)],
  [(p136,p173),(p523,p558)],
  [(p254,p494),(p740,p1012)],
  [(p87,p153),(p780,p962)],
  [(p82,p197),(p885,p994)]]
theorem hard : HardOne (@project 3 1 true) (query 9) := by
  apply check_hard _ _ blocks <;> decide
end B311_9
namespace B311_18
private def p10 : Dom 3 1 true := ⟨10,by decide⟩
private def p29 : Dom 3 1 true := ⟨29,by decide⟩
private def p33 : Dom 3 1 true := ⟨33,by decide⟩
private def p56 : Dom 3 1 true := ⟨56,by decide⟩
private def p67 : Dom 3 1 true := ⟨67,by decide⟩
private def p70 : Dom 3 1 true := ⟨70,by decide⟩
private def p72 : Dom 3 1 true := ⟨72,by decide⟩
private def p76 : Dom 3 1 true := ⟨76,by decide⟩
private def p82 : Dom 3 1 true := ⟨82,by decide⟩
private def p102 : Dom 3 1 true := ⟨102,by decide⟩
private def p111 : Dom 3 1 true := ⟨111,by decide⟩
private def p123 : Dom 3 1 true := ⟨123,by decide⟩
private def p124 : Dom 3 1 true := ⟨124,by decide⟩
private def p151 : Dom 3 1 true := ⟨151,by decide⟩
private def p161 : Dom 3 1 true := ⟨161,by decide⟩
private def p180 : Dom 3 1 true := ⟨180,by decide⟩
private def p182 : Dom 3 1 true := ⟨182,by decide⟩
private def p184 : Dom 3 1 true := ⟨184,by decide⟩
private def p191 : Dom 3 1 true := ⟨191,by decide⟩
private def p210 : Dom 3 1 true := ⟨210,by decide⟩
private def p217 : Dom 3 1 true := ⟨217,by decide⟩
private def p235 : Dom 3 1 true := ⟨235,by decide⟩
private def p247 : Dom 3 1 true := ⟨247,by decide⟩
private def p251 : Dom 3 1 true := ⟨251,by decide⟩
private def p254 : Dom 3 1 true := ⟨254,by decide⟩
private def p266 : Dom 3 1 true := ⟨266,by decide⟩
private def p267 : Dom 3 1 true := ⟨267,by decide⟩
private def p269 : Dom 3 1 true := ⟨269,by decide⟩
private def p270 : Dom 3 1 true := ⟨270,by decide⟩
private def p286 : Dom 3 1 true := ⟨286,by decide⟩
private def p296 : Dom 3 1 true := ⟨296,by decide⟩
private def p307 : Dom 3 1 true := ⟨307,by decide⟩
private def p311 : Dom 3 1 true := ⟨311,by decide⟩
private def p338 : Dom 3 1 true := ⟨338,by decide⟩
private def p344 : Dom 3 1 true := ⟨344,by decide⟩
private def p367 : Dom 3 1 true := ⟨367,by decide⟩
private def p376 : Dom 3 1 true := ⟨376,by decide⟩
private def p383 : Dom 3 1 true := ⟨383,by decide⟩
private def p388 : Dom 3 1 true := ⟨388,by decide⟩
private def p390 : Dom 3 1 true := ⟨390,by decide⟩
private def p391 : Dom 3 1 true := ⟨391,by decide⟩
private def p405 : Dom 3 1 true := ⟨405,by decide⟩
private def p422 : Dom 3 1 true := ⟨422,by decide⟩
private def p424 : Dom 3 1 true := ⟨424,by decide⟩
private def p429 : Dom 3 1 true := ⟨429,by decide⟩
private def p433 : Dom 3 1 true := ⟨433,by decide⟩
private def p442 : Dom 3 1 true := ⟨442,by decide⟩
private def p453 : Dom 3 1 true := ⟨453,by decide⟩
private def p472 : Dom 3 1 true := ⟨472,by decide⟩
private def p473 : Dom 3 1 true := ⟨473,by decide⟩
private def p488 : Dom 3 1 true := ⟨488,by decide⟩
private def p491 : Dom 3 1 true := ⟨491,by decide⟩
private def p494 : Dom 3 1 true := ⟨494,by decide⟩
private def p503 : Dom 3 1 true := ⟨503,by decide⟩
private def p504 : Dom 3 1 true := ⟨504,by decide⟩
private def p538 : Dom 3 1 true := ⟨538,by decide⟩
private def p547 : Dom 3 1 true := ⟨547,by decide⟩
private def p572 : Dom 3 1 true := ⟨572,by decide⟩
private def p578 : Dom 3 1 true := ⟨578,by decide⟩
private def p583 : Dom 3 1 true := ⟨583,by decide⟩
private def p584 : Dom 3 1 true := ⟨584,by decide⟩
private def p600 : Dom 3 1 true := ⟨600,by decide⟩
private def p619 : Dom 3 1 true := ⟨619,by decide⟩
private def p625 : Dom 3 1 true := ⟨625,by decide⟩
private def p639 : Dom 3 1 true := ⟨639,by decide⟩
private def p647 : Dom 3 1 true := ⟨647,by decide⟩
private def p648 : Dom 3 1 true := ⟨648,by decide⟩
private def p650 : Dom 3 1 true := ⟨650,by decide⟩
private def p651 : Dom 3 1 true := ⟨651,by decide⟩
private def p667 : Dom 3 1 true := ⟨667,by decide⟩
private def p680 : Dom 3 1 true := ⟨680,by decide⟩
private def p682 : Dom 3 1 true := ⟨682,by decide⟩
private def p698 : Dom 3 1 true := ⟨698,by decide⟩
private def p709 : Dom 3 1 true := ⟨709,by decide⟩
private def p718 : Dom 3 1 true := ⟨718,by decide⟩
private def p719 : Dom 3 1 true := ⟨719,by decide⟩
private def p723 : Dom 3 1 true := ⟨723,by decide⟩
private def p737 : Dom 3 1 true := ⟨737,by decide⟩
private def p740 : Dom 3 1 true := ⟨740,by decide⟩
private def p750 : Dom 3 1 true := ⟨750,by decide⟩
private def p765 : Dom 3 1 true := ⟨765,by decide⟩
private def p776 : Dom 3 1 true := ⟨776,by decide⟩
private def p782 : Dom 3 1 true := ⟨782,by decide⟩
private def p794 : Dom 3 1 true := ⟨794,by decide⟩
private def p798 : Dom 3 1 true := ⟨798,by decide⟩
private def p799 : Dom 3 1 true := ⟨799,by decide⟩
private def p807 : Dom 3 1 true := ⟨807,by decide⟩
private def p810 : Dom 3 1 true := ⟨810,by decide⟩
private def p819 : Dom 3 1 true := ⟨819,by decide⟩
private def p826 : Dom 3 1 true := ⟨826,by decide⟩
private def p840 : Dom 3 1 true := ⟨840,by decide⟩
private def p870 : Dom 3 1 true := ⟨870,by decide⟩
private def p872 : Dom 3 1 true := ⟨872,by decide⟩
private def p881 : Dom 3 1 true := ⟨881,by decide⟩
private def p882 : Dom 3 1 true := ⟨882,by decide⟩
private def p886 : Dom 3 1 true := ⟨886,by decide⟩
private def p906 : Dom 3 1 true := ⟨906,by decide⟩
private def p907 : Dom 3 1 true := ⟨907,by decide⟩
private def p920 : Dom 3 1 true := ⟨920,by decide⟩
private def p950 : Dom 3 1 true := ⟨950,by decide⟩
private def p963 : Dom 3 1 true := ⟨963,by decide⟩
private def p969 : Dom 3 1 true := ⟨969,by decide⟩
private def p980 : Dom 3 1 true := ⟨980,by decide⟩
private def p981 : Dom 3 1 true := ⟨981,by decide⟩
private def p985 : Dom 3 1 true := ⟨985,by decide⟩
private def p1000 : Dom 3 1 true := ⟨1000,by decide⟩
private def p1005 : Dom 3 1 true := ⟨1005,by decide⟩
private def p1010 : Dom 3 1 true := ⟨1010,by decide⟩
private def p1012 : Dom 3 1 true := ⟨1012,by decide⟩
private def p1022 : Dom 3 1 true := ⟨1022,by decide⟩
private def blocks : List (Block (Dom 3 1 true)) := [
  [(p191,p422),(p625,p872)],
  [(p111,p217),(p600,p750)],
  [(p70,p311),(p639,p782)],
  [(p72,p424),(p619,p907)],
  [(p266,p286),(p870,p882)],
  [(p123,p180),(p794,p981)],
  [(p182,p494),(p667,p963)],
  [(p82,p270),(p578,p798)],
  [(p102,p247),(p840,p985)],
  [(p251,p429),(p718,p920)],
  [(p254,p391),(p647,p1022)],
  [(p442,p503),(p648,p709)],
  [(p338,p367),(p969,p1012)],
  [(p10,p269),(p723,p980)],
  [(p161,p433),(p547,p819)],
  [(p235,p388),(p584,p807)],
  [(p56,p210),(p307,p473)],
  [(p67,p383),(p650,p950)],
  [(p344,p390),(p819,p1005)],
  [(p124,p491),(p737,p886)],
  [(p719,p765),(p776,p826)],
  [(p33,p504),(p680,p881)],
  [(p76,p472),(p651,p799)],
  [(p572,p740),(p810,p1010)],
  [(p151,p453),(p698,p1000)],
  [(p376,p405),(p583,p682)],
  [(p29,p254),(p267,p488)],
  [(p184,p296),(p538,p906)]]
theorem hard : HardOne (@project 3 1 true) (query 18) := by
  apply check_hard _ _ blocks <;> decide
end B311_18
end C03FiveFormal
