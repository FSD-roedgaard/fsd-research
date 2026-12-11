import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B211_5
private def p4 : Dom 2 1 true := ⟨4,by decide⟩
private def p31 : Dom 2 1 true := ⟨31,by decide⟩
private def p33 : Dom 2 1 true := ⟨33,by decide⟩
private def p35 : Dom 2 1 true := ⟨35,by decide⟩
private def p44 : Dom 2 1 true := ⟨44,by decide⟩
private def p54 : Dom 2 1 true := ⟨54,by decide⟩
private def p60 : Dom 2 1 true := ⟨60,by decide⟩
private def p62 : Dom 2 1 true := ⟨62,by decide⟩
private def p66 : Dom 2 1 true := ⟨66,by decide⟩
private def p67 : Dom 2 1 true := ⟨67,by decide⟩
private def p69 : Dom 2 1 true := ⟨69,by decide⟩
private def p82 : Dom 2 1 true := ⟨82,by decide⟩
private def p97 : Dom 2 1 true := ⟨97,by decide⟩
private def p98 : Dom 2 1 true := ⟨98,by decide⟩
private def p106 : Dom 2 1 true := ⟨106,by decide⟩
private def p113 : Dom 2 1 true := ⟨113,by decide⟩
private def p114 : Dom 2 1 true := ⟨114,by decide⟩
private def p122 : Dom 2 1 true := ⟨122,by decide⟩
private def p140 : Dom 2 1 true := ⟨140,by decide⟩
private def p180 : Dom 2 1 true := ⟨180,by decide⟩
private def p203 : Dom 2 1 true := ⟨203,by decide⟩
private def p211 : Dom 2 1 true := ⟨211,by decide⟩
private def p213 : Dom 2 1 true := ⟨213,by decide⟩
private def p225 : Dom 2 1 true := ⟨225,by decide⟩
private def p231 : Dom 2 1 true := ⟨231,by decide⟩
private def p261 : Dom 2 1 true := ⟨261,by decide⟩
private def p277 : Dom 2 1 true := ⟨277,by decide⟩
private def p291 : Dom 2 1 true := ⟨291,by decide⟩
private def p297 : Dom 2 1 true := ⟨297,by decide⟩
private def p299 : Dom 2 1 true := ⟨299,by decide⟩
private def p302 : Dom 2 1 true := ⟨302,by decide⟩
private def p310 : Dom 2 1 true := ⟨310,by decide⟩
private def p315 : Dom 2 1 true := ⟨315,by decide⟩
private def p316 : Dom 2 1 true := ⟨316,by decide⟩
private def p322 : Dom 2 1 true := ⟨322,by decide⟩
private def p325 : Dom 2 1 true := ⟨325,by decide⟩
private def p339 : Dom 2 1 true := ⟨339,by decide⟩
private def p341 : Dom 2 1 true := ⟨341,by decide⟩
private def p347 : Dom 2 1 true := ⟨347,by decide⟩
private def p353 : Dom 2 1 true := ⟨353,by decide⟩
private def p359 : Dom 2 1 true := ⟨359,by decide⟩
private def p388 : Dom 2 1 true := ⟨388,by decide⟩
private def p389 : Dom 2 1 true := ⟨389,by decide⟩
private def p396 : Dom 2 1 true := ⟨396,by decide⟩
private def p399 : Dom 2 1 true := ⟨399,by decide⟩
private def p406 : Dom 2 1 true := ⟨406,by decide⟩
private def p419 : Dom 2 1 true := ⟨419,by decide⟩
private def p427 : Dom 2 1 true := ⟨427,by decide⟩
private def p441 : Dom 2 1 true := ⟨441,by decide⟩
private def p444 : Dom 2 1 true := ⟨444,by decide⟩
private def p450 : Dom 2 1 true := ⟨450,by decide⟩
private def p466 : Dom 2 1 true := ⟨466,by decide⟩
private def p476 : Dom 2 1 true := ⟨476,by decide⟩
private def p481 : Dom 2 1 true := ⟨481,by decide⟩
private def p482 : Dom 2 1 true := ⟨482,by decide⟩
private def p497 : Dom 2 1 true := ⟨497,by decide⟩
private def p508 : Dom 2 1 true := ⟨508,by decide⟩
private def p534 : Dom 2 1 true := ⟨534,by decide⟩
private def p542 : Dom 2 1 true := ⟨542,by decide⟩
private def p543 : Dom 2 1 true := ⟨543,by decide⟩
private def p564 : Dom 2 1 true := ⟨564,by decide⟩
private def p566 : Dom 2 1 true := ⟨566,by decide⟩
private def p569 : Dom 2 1 true := ⟨569,by decide⟩
private def p571 : Dom 2 1 true := ⟨571,by decide⟩
private def p572 : Dom 2 1 true := ⟨572,by decide⟩
private def p574 : Dom 2 1 true := ⟨574,by decide⟩
private def p595 : Dom 2 1 true := ⟨595,by decide⟩
private def p617 : Dom 2 1 true := ⟨617,by decide⟩
private def p625 : Dom 2 1 true := ⟨625,by decide⟩
private def p639 : Dom 2 1 true := ⟨639,by decide⟩
private def p655 : Dom 2 1 true := ⟨655,by decide⟩
private def p661 : Dom 2 1 true := ⟨661,by decide⟩
private def p662 : Dom 2 1 true := ⟨662,by decide⟩
private def p671 : Dom 2 1 true := ⟨671,by decide⟩
private def p673 : Dom 2 1 true := ⟨673,by decide⟩
private def p691 : Dom 2 1 true := ⟨691,by decide⟩
private def p702 : Dom 2 1 true := ⟨702,by decide⟩
private def p709 : Dom 2 1 true := ⟨709,by decide⟩
private def p723 : Dom 2 1 true := ⟨723,by decide⟩
private def p733 : Dom 2 1 true := ⟨733,by decide⟩
private def p745 : Dom 2 1 true := ⟨745,by decide⟩
private def p753 : Dom 2 1 true := ⟨753,by decide⟩
private def p759 : Dom 2 1 true := ⟨759,by decide⟩
private def p764 : Dom 2 1 true := ⟨764,by decide⟩
private def p780 : Dom 2 1 true := ⟨780,by decide⟩
private def p781 : Dom 2 1 true := ⟨781,by decide⟩
private def p783 : Dom 2 1 true := ⟨783,by decide⟩
private def p799 : Dom 2 1 true := ⟨799,by decide⟩
private def p851 : Dom 2 1 true := ⟨851,by decide⟩
private def p879 : Dom 2 1 true := ⟨879,by decide⟩
private def p887 : Dom 2 1 true := ⟨887,by decide⟩
private def p892 : Dom 2 1 true := ⟨892,by decide⟩
private def p900 : Dom 2 1 true := ⟨900,by decide⟩
private def p902 : Dom 2 1 true := ⟨902,by decide⟩
private def p911 : Dom 2 1 true := ⟨911,by decide⟩
private def p917 : Dom 2 1 true := ⟨917,by decide⟩
private def p925 : Dom 2 1 true := ⟨925,by decide⟩
private def p934 : Dom 2 1 true := ⟨934,by decide⟩
private def p939 : Dom 2 1 true := ⟨939,by decide⟩
private def p940 : Dom 2 1 true := ⟨940,by decide⟩
private def p950 : Dom 2 1 true := ⟨950,by decide⟩
private def p955 : Dom 2 1 true := ⟨955,by decide⟩
private def p962 : Dom 2 1 true := ⟨962,by decide⟩
private def p979 : Dom 2 1 true := ⟨979,by decide⟩
private def p993 : Dom 2 1 true := ⟨993,by decide⟩
private def p1010 : Dom 2 1 true := ⟨1010,by decide⟩
private def p1023 : Dom 2 1 true := ⟨1023,by decide⟩
private def blocks : List (Block (Dom 2 1 true)) := [
  [(p31,p44),(p450,p497)],
  [(p114,p482),(p534,p902)],
  [(p299,p444),(p566,p673)],
  [(p60,p66),(p315,p325)],
  [(p4,p341),(p759,p934)],
  [(p82,p231),(p359,p466)],
  [(p399,p481),(p543,p625)],
  [(p542,p709),(p887,p940)],
  [(p97,p213),(p799,p939)],
  [(p122,p388),(p572,p962)],
  [(p140,p508),(p655,p1023)],
  [(p564,p595),(p917,p1010)],
  [(p211,p302),(p753,p780)],
  [(p62,p180),(p569,p691)],
  [(p225,p396),(p702,p979)],
  [(p310,p353),(p950,p993)],
  [(p277,p339),(p661,p723)],
  [(p106,p406),(p574,p962)],
  [(p261,p291),(p389,p419)],
  [(p69,p113),(p733,p745)],
  [(p617,p702),(p851,p900)],
  [(p316,p476),(p879,p911)],
  [(p203,p347),(p671,p783)],
  [(p571,p764),(p892,p955)],
  [(p322,p427),(p639,p662)],
  [(p297,p441),(p781,p925)],
  [(p54,p291),(p702,p939)],
  [(p33,p35),(p66,p67),(p97,p98)]]
theorem hard : HardOne (@project 2 1 true) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B211_5
namespace B211_24
private def p4 : Dom 2 1 true := ⟨4,by decide⟩
private def p14 : Dom 2 1 true := ⟨14,by decide⟩
private def p23 : Dom 2 1 true := ⟨23,by decide⟩
private def p28 : Dom 2 1 true := ⟨28,by decide⟩
private def p36 : Dom 2 1 true := ⟨36,by decide⟩
private def p38 : Dom 2 1 true := ⟨38,by decide⟩
private def p44 : Dom 2 1 true := ⟨44,by decide⟩
private def p49 : Dom 2 1 true := ⟨49,by decide⟩
private def p54 : Dom 2 1 true := ⟨54,by decide⟩
private def p57 : Dom 2 1 true := ⟨57,by decide⟩
private def p75 : Dom 2 1 true := ⟨75,by decide⟩
private def p76 : Dom 2 1 true := ⟨76,by decide⟩
private def p92 : Dom 2 1 true := ⟨92,by decide⟩
private def p114 : Dom 2 1 true := ⟨114,by decide⟩
private def p119 : Dom 2 1 true := ⟨119,by decide⟩
private def p127 : Dom 2 1 true := ⟨127,by decide⟩
private def p132 : Dom 2 1 true := ⟨132,by decide⟩
private def p133 : Dom 2 1 true := ⟨133,by decide⟩
private def p159 : Dom 2 1 true := ⟨159,by decide⟩
private def p161 : Dom 2 1 true := ⟨161,by decide⟩
private def p163 : Dom 2 1 true := ⟨163,by decide⟩
private def p171 : Dom 2 1 true := ⟨171,by decide⟩
private def p172 : Dom 2 1 true := ⟨172,by decide⟩
private def p174 : Dom 2 1 true := ⟨174,by decide⟩
private def p182 : Dom 2 1 true := ⟨182,by decide⟩
private def p190 : Dom 2 1 true := ⟨190,by decide⟩
private def p196 : Dom 2 1 true := ⟨196,by decide⟩
private def p211 : Dom 2 1 true := ⟨211,by decide⟩
private def p213 : Dom 2 1 true := ⟨213,by decide⟩
private def p244 : Dom 2 1 true := ⟨244,by decide⟩
private def p252 : Dom 2 1 true := ⟨252,by decide⟩
private def p289 : Dom 2 1 true := ⟨289,by decide⟩
private def p308 : Dom 2 1 true := ⟨308,by decide⟩
private def p315 : Dom 2 1 true := ⟨315,by decide⟩
private def p316 : Dom 2 1 true := ⟨316,by decide⟩
private def p370 : Dom 2 1 true := ⟨370,by decide⟩
private def p378 : Dom 2 1 true := ⟨378,by decide⟩
private def p389 : Dom 2 1 true := ⟨389,by decide⟩
private def p414 : Dom 2 1 true := ⟨414,by decide⟩
private def p419 : Dom 2 1 true := ⟨419,by decide⟩
private def p425 : Dom 2 1 true := ⟨425,by decide⟩
private def p428 : Dom 2 1 true := ⟨428,by decide⟩
private def p436 : Dom 2 1 true := ⟨436,by decide⟩
private def p458 : Dom 2 1 true := ⟨458,by decide⟩
private def p468 : Dom 2 1 true := ⟨468,by decide⟩
private def p476 : Dom 2 1 true := ⟨476,by decide⟩
private def p516 : Dom 2 1 true := ⟨516,by decide⟩
private def p517 : Dom 2 1 true := ⟨517,by decide⟩
private def p535 : Dom 2 1 true := ⟨535,by decide⟩
private def p545 : Dom 2 1 true := ⟨545,by decide⟩
private def p547 : Dom 2 1 true := ⟨547,by decide⟩
private def p553 : Dom 2 1 true := ⟨553,by decide⟩
private def p556 : Dom 2 1 true := ⟨556,by decide⟩
private def p566 : Dom 2 1 true := ⟨566,by decide⟩
private def p571 : Dom 2 1 true := ⟨571,by decide⟩
private def p587 : Dom 2 1 true := ⟨587,by decide⟩
private def p588 : Dom 2 1 true := ⟨588,by decide⟩
private def p594 : Dom 2 1 true := ⟨594,by decide⟩
private def p596 : Dom 2 1 true := ⟨596,by decide⟩
private def p603 : Dom 2 1 true := ⟨603,by decide⟩
private def p618 : Dom 2 1 true := ⟨618,by decide⟩
private def p631 : Dom 2 1 true := ⟨631,by decide⟩
private def p634 : Dom 2 1 true := ⟨634,by decide⟩
private def p645 : Dom 2 1 true := ⟨645,by decide⟩
private def p646 : Dom 2 1 true := ⟨646,by decide⟩
private def p661 : Dom 2 1 true := ⟨661,by decide⟩
private def p668 : Dom 2 1 true := ⟨668,by decide⟩
private def p676 : Dom 2 1 true := ⟨676,by decide⟩
private def p684 : Dom 2 1 true := ⟨684,by decide⟩
private def p689 : Dom 2 1 true := ⟨689,by decide⟩
private def p697 : Dom 2 1 true := ⟨697,by decide⟩
private def p699 : Dom 2 1 true := ⟨699,by decide⟩
private def p738 : Dom 2 1 true := ⟨738,by decide⟩
private def p767 : Dom 2 1 true := ⟨767,by decide⟩
private def p775 : Dom 2 1 true := ⟨775,by decide⟩
private def p801 : Dom 2 1 true := ⟨801,by decide⟩
private def p806 : Dom 2 1 true := ⟨806,by decide⟩
private def p814 : Dom 2 1 true := ⟨814,by decide⟩
private def p817 : Dom 2 1 true := ⟨817,by decide⟩
private def p819 : Dom 2 1 true := ⟨819,by decide⟩
private def p860 : Dom 2 1 true := ⟨860,by decide⟩
private def p874 : Dom 2 1 true := ⟨874,by decide⟩
private def p917 : Dom 2 1 true := ⟨917,by decide⟩
private def p937 : Dom 2 1 true := ⟨937,by decide⟩
private def p945 : Dom 2 1 true := ⟨945,by decide⟩
private def p947 : Dom 2 1 true := ⟨947,by decide⟩
private def p948 : Dom 2 1 true := ⟨948,by decide⟩
private def p956 : Dom 2 1 true := ⟨956,by decide⟩
private def p958 : Dom 2 1 true := ⟨958,by decide⟩
private def p972 : Dom 2 1 true := ⟨972,by decide⟩
private def p979 : Dom 2 1 true := ⟨979,by decide⟩
private def p988 : Dom 2 1 true := ⟨988,by decide⟩
private def p1004 : Dom 2 1 true := ⟨1004,by decide⟩
private def blocks : List (Block (Dom 2 1 true)) := [
  [(p378,p458),(p860,p1004)],
  [(p196,p289),(p588,p937)],
  [(p119,p159),(p316,p468)],
  [(p75,p190),(p535,p738)],
  [(p127,p370),(p689,p956)],
  [(p44,p49),(p676,p697)],
  [(p36,p182),(p806,p948)],
  [(p23,p76),(p556,p631)],
  [(p54,p133),(p566,p645)],
  [(p14,p244),(p517,p767)],
  [(p547,p587),(p948,p988)],
  [(p535,p634),(p775,p874)],
  [(p171,p196),(p819,p860)],
  [(p38,p428),(p699,p817)],
  [(p211,p315),(p571,p979)],
  [(p114,p172),(p545,p767)],
  [(p389,p476),(p917,p972)],
  [(p161,p174),(p945,p958)],
  [(p419,p436),(p588,p603)],
  [(p57,p414),(p646,p801)],
  [(p213,p425),(p594,p814)],
  [(p28,p132),(p516,p668)],
  [(p4,p252),(p596,p684)],
  [(p92,p163),(p618,p661)],
  [(p174,p308),(p553,p947)]]
theorem hard : HardOne (@project 2 1 true) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B211_24
end C03FiveFormal
