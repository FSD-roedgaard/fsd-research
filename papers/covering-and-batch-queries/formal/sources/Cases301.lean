import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B301_9
private def p63 : Dom 3 0 true := ⟨63,by decide⟩
private def p67 : Dom 3 0 true := ⟨67,by decide⟩
private def p75 : Dom 3 0 true := ⟨75,by decide⟩
private def p78 : Dom 3 0 true := ⟨78,by decide⟩
private def p90 : Dom 3 0 true := ⟨90,by decide⟩
private def p91 : Dom 3 0 true := ⟨91,by decide⟩
private def p94 : Dom 3 0 true := ⟨94,by decide⟩
private def p97 : Dom 3 0 true := ⟨97,by decide⟩
private def p98 : Dom 3 0 true := ⟨98,by decide⟩
private def p101 : Dom 3 0 true := ⟨101,by decide⟩
private def p105 : Dom 3 0 true := ⟨105,by decide⟩
private def p109 : Dom 3 0 true := ⟨109,by decide⟩
private def p132 : Dom 3 0 true := ⟨132,by decide⟩
private def p135 : Dom 3 0 true := ⟨135,by decide⟩
private def p151 : Dom 3 0 true := ⟨151,by decide⟩
private def p166 : Dom 3 0 true := ⟨166,by decide⟩
private def p174 : Dom 3 0 true := ⟨174,by decide⟩
private def p182 : Dom 3 0 true := ⟨182,by decide⟩
private def p197 : Dom 3 0 true := ⟨197,by decide⟩
private def p204 : Dom 3 0 true := ⟨204,by decide⟩
private def p210 : Dom 3 0 true := ⟨210,by decide⟩
private def p218 : Dom 3 0 true := ⟨218,by decide⟩
private def p219 : Dom 3 0 true := ⟨219,by decide⟩
private def p234 : Dom 3 0 true := ⟨234,by decide⟩
private def p249 : Dom 3 0 true := ⟨249,by decide⟩
private def p250 : Dom 3 0 true := ⟨250,by decide⟩
private def p335 : Dom 3 0 true := ⟨335,by decide⟩
private def p342 : Dom 3 0 true := ⟨342,by decide⟩
private def p343 : Dom 3 0 true := ⟨343,by decide⟩
private def p346 : Dom 3 0 true := ⟨346,by decide⟩
private def p354 : Dom 3 0 true := ⟨354,by decide⟩
private def p358 : Dom 3 0 true := ⟨358,by decide⟩
private def p362 : Dom 3 0 true := ⟨362,by decide⟩
private def p365 : Dom 3 0 true := ⟨365,by decide⟩
private def p369 : Dom 3 0 true := ⟨369,by decide⟩
private def p370 : Dom 3 0 true := ⟨370,by decide⟩
private def p373 : Dom 3 0 true := ⟨373,by decide⟩
private def p382 : Dom 3 0 true := ⟨382,by decide⟩
private def p388 : Dom 3 0 true := ⟨388,by decide⟩
private def p404 : Dom 3 0 true := ⟨404,by decide⟩
private def p412 : Dom 3 0 true := ⟨412,by decide⟩
private def p415 : Dom 3 0 true := ⟨415,by decide⟩
private def p459 : Dom 3 0 true := ⟨459,by decide⟩
private def p461 : Dom 3 0 true := ⟨461,by decide⟩
private def p468 : Dom 3 0 true := ⟨468,by decide⟩
private def p481 : Dom 3 0 true := ⟨481,by decide⟩
private def p482 : Dom 3 0 true := ⟨482,by decide⟩
private def p489 : Dom 3 0 true := ⟨489,by decide⟩
private def p492 : Dom 3 0 true := ⟨492,by decide⟩
private def p505 : Dom 3 0 true := ⟨505,by decide⟩
private def p578 : Dom 3 0 true := ⟨578,by decide⟩
private def p582 : Dom 3 0 true := ⟨582,by decide⟩
private def p583 : Dom 3 0 true := ⟨583,by decide⟩
private def p591 : Dom 3 0 true := ⟨591,by decide⟩
private def p594 : Dom 3 0 true := ⟨594,by decide⟩
private def p599 : Dom 3 0 true := ⟨599,by decide⟩
private def p607 : Dom 3 0 true := ⟨607,by decide⟩
private def p610 : Dom 3 0 true := ⟨610,by decide⟩
private def p613 : Dom 3 0 true := ⟨613,by decide⟩
private def p614 : Dom 3 0 true := ⟨614,by decide⟩
private def p618 : Dom 3 0 true := ⟨618,by decide⟩
private def p622 : Dom 3 0 true := ⟨622,by decide⟩
private def p625 : Dom 3 0 true := ⟨625,by decide⟩
private def p629 : Dom 3 0 true := ⟨629,by decide⟩
private def p637 : Dom 3 0 true := ⟨637,by decide⟩
private def p638 : Dom 3 0 true := ⟨638,by decide⟩
private def p644 : Dom 3 0 true := ⟨644,by decide⟩
private def p652 : Dom 3 0 true := ⟨652,by decide⟩
private def p675 : Dom 3 0 true := ⟨675,by decide⟩
private def p691 : Dom 3 0 true := ⟨691,by decide⟩
private def p702 : Dom 3 0 true := ⟨702,by decide⟩
private def p708 : Dom 3 0 true := ⟨708,by decide⟩
private def p731 : Dom 3 0 true := ⟨731,by decide⟩
private def p740 : Dom 3 0 true := ⟨740,by decide⟩
private def p748 : Dom 3 0 true := ⟨748,by decide⟩
private def p751 : Dom 3 0 true := ⟨751,by decide⟩
private def p756 : Dom 3 0 true := ⟨756,by decide⟩
private def p761 : Dom 3 0 true := ⟨761,by decide⟩
private def p762 : Dom 3 0 true := ⟨762,by decide⟩
private def p764 : Dom 3 0 true := ⟨764,by decide⟩
private def p850 : Dom 3 0 true := ⟨850,by decide⟩
private def p859 : Dom 3 0 true := ⟨859,by decide⟩
private def p862 : Dom 3 0 true := ⟨862,by decide⟩
private def p865 : Dom 3 0 true := ⟨865,by decide⟩
private def p866 : Dom 3 0 true := ⟨866,by decide⟩
private def p878 : Dom 3 0 true := ⟨878,by decide⟩
private def p881 : Dom 3 0 true := ⟨881,by decide⟩
private def p889 : Dom 3 0 true := ⟨889,by decide⟩
private def p900 : Dom 3 0 true := ⟨900,by decide⟩
private def p909 : Dom 3 0 true := ⟨909,by decide⟩
private def p931 : Dom 3 0 true := ⟨931,by decide⟩
private def p934 : Dom 3 0 true := ⟨934,by decide⟩
private def p937 : Dom 3 0 true := ⟨937,by decide⟩
private def p942 : Dom 3 0 true := ⟨942,by decide⟩
private def p947 : Dom 3 0 true := ⟨947,by decide⟩
private def p950 : Dom 3 0 true := ⟨950,by decide⟩
private def p953 : Dom 3 0 true := ⟨953,by decide⟩
private def p955 : Dom 3 0 true := ⟨955,by decide⟩
private def p956 : Dom 3 0 true := ⟨956,by decide⟩
private def p962 : Dom 3 0 true := ⟨962,by decide⟩
private def p964 : Dom 3 0 true := ⟨964,by decide⟩
private def p972 : Dom 3 0 true := ⟨972,by decide⟩
private def p981 : Dom 3 0 true := ⟨981,by decide⟩
private def p987 : Dom 3 0 true := ⟨987,by decide⟩
private def p1002 : Dom 3 0 true := ⟨1002,by decide⟩
private def p1017 : Dom 3 0 true := ⟨1017,by decide⟩
private def p1020 : Dom 3 0 true := ⟨1020,by decide⟩
private def blocks : List (Block (Dom 3 0 true)) := [
  [(p75,p210),(p613,p764)],
  [(p578,p761),(p889,p962)],
  [(p132,p166),(p343,p373)],
  [(p78,p91),(p492,p505)],
  [(p63,p459),(p583,p947)],
  [(p174,p481),(p756,p955)],
  [(p482,p489),(p629,p638)],
  [(p98,p204),(p866,p972)],
  [(p67,p365),(p591,p865)],
  [(p105,p250),(p599,p708)],
  [(p618,p740),(p859,p981)],
  [(p219,p358),(p751,p850)],
  [(p675,p748),(p950,p1017)],
  [(p234,p369),(p625,p1002)],
  [(p101,p109),(p354,p362)],
  [(p97,p370),(p637,p878)],
  [(p135,p249),(p644,p762)],
  [(p90,p342),(p594,p862)],
  [(p691,p702),(p931,p942)],
  [(p151,p388),(p610,p881)],
  [(p934,p953),(p964,p987)],
  [(p404,p412),(p614,p622)],
  [(p182,p335),(p607,p934)],
  [(p218,p415),(p761,p956)],
  [(p346,p382),(p909,p937)],
  [(p197,p482),(p731,p1020)],
  [(p94,p468),(p582,p972)],
  [(p197,p461),(p652,p900)]]
theorem hard : HardOne (@project 3 0 true) (query 9) := by
  apply check_hard _ _ blocks <;> decide
end B301_9
namespace B301_18
private def p33 : Dom 3 0 true := ⟨33,by decide⟩
private def p39 : Dom 3 0 true := ⟨39,by decide⟩
private def p43 : Dom 3 0 true := ⟨43,by decide⟩
private def p47 : Dom 3 0 true := ⟨47,by decide⟩
private def p51 : Dom 3 0 true := ⟨51,by decide⟩
private def p53 : Dom 3 0 true := ⟨53,by decide⟩
private def p57 : Dom 3 0 true := ⟨57,by decide⟩
private def p63 : Dom 3 0 true := ⟨63,by decide⟩
private def p67 : Dom 3 0 true := ⟨67,by decide⟩
private def p70 : Dom 3 0 true := ⟨70,by decide⟩
private def p82 : Dom 3 0 true := ⟨82,by decide⟩
private def p83 : Dom 3 0 true := ⟨83,by decide⟩
private def p90 : Dom 3 0 true := ⟨90,by decide⟩
private def p95 : Dom 3 0 true := ⟨95,by decide⟩
private def p97 : Dom 3 0 true := ⟨97,by decide⟩
private def p121 : Dom 3 0 true := ⟨121,by decide⟩
private def p161 : Dom 3 0 true := ⟨161,by decide⟩
private def p166 : Dom 3 0 true := ⟨166,by decide⟩
private def p171 : Dom 3 0 true := ⟨171,by decide⟩
private def p179 : Dom 3 0 true := ⟨179,by decide⟩
private def p185 : Dom 3 0 true := ⟨185,by decide⟩
private def p190 : Dom 3 0 true := ⟨190,by decide⟩
private def p197 : Dom 3 0 true := ⟨197,by decide⟩
private def p205 : Dom 3 0 true := ⟨205,by decide⟩
private def p210 : Dom 3 0 true := ⟨210,by decide⟩
private def p213 : Dom 3 0 true := ⟨213,by decide⟩
private def p218 : Dom 3 0 true := ⟨218,by decide⟩
private def p226 : Dom 3 0 true := ⟨226,by decide⟩
private def p231 : Dom 3 0 true := ⟨231,by decide⟩
private def p236 : Dom 3 0 true := ⟨236,by decide⟩
private def p247 : Dom 3 0 true := ⟨247,by decide⟩
private def p291 : Dom 3 0 true := ⟨291,by decide⟩
private def p295 : Dom 3 0 true := ⟨295,by decide⟩
private def p323 : Dom 3 0 true := ⟨323,by decide⟩
private def p335 : Dom 3 0 true := ⟨335,by decide⟩
private def p347 : Dom 3 0 true := ⟨347,by decide⟩
private def p369 : Dom 3 0 true := ⟨369,by decide⟩
private def p388 : Dom 3 0 true := ⟨388,by decide⟩
private def p413 : Dom 3 0 true := ⟨413,by decide⟩
private def p417 : Dom 3 0 true := ⟨417,by decide⟩
private def p425 : Dom 3 0 true := ⟨425,by decide⟩
private def p428 : Dom 3 0 true := ⟨428,by decide⟩
private def p430 : Dom 3 0 true := ⟨430,by decide⟩
private def p433 : Dom 3 0 true := ⟨433,by decide⟩
private def p438 : Dom 3 0 true := ⟨438,by decide⟩
private def p450 : Dom 3 0 true := ⟨450,by decide⟩
private def p452 : Dom 3 0 true := ⟨452,by decide⟩
private def p458 : Dom 3 0 true := ⟨458,by decide⟩
private def p459 : Dom 3 0 true := ⟨459,by decide⟩
private def p467 : Dom 3 0 true := ⟨467,by decide⟩
private def p489 : Dom 3 0 true := ⟨489,by decide⟩
private def p495 : Dom 3 0 true := ⟨495,by decide⟩
private def p497 : Dom 3 0 true := ⟨497,by decide⟩
private def p503 : Dom 3 0 true := ⟨503,by decide⟩
private def p505 : Dom 3 0 true := ⟨505,by decide⟩
private def p549 : Dom 3 0 true := ⟨549,by decide⟩
private def p551 : Dom 3 0 true := ⟨551,by decide⟩
private def p553 : Dom 3 0 true := ⟨553,by decide⟩
private def p559 : Dom 3 0 true := ⟨559,by decide⟩
private def p561 : Dom 3 0 true := ⟨561,by decide⟩
private def p571 : Dom 3 0 true := ⟨571,by decide⟩
private def p573 : Dom 3 0 true := ⟨573,by decide⟩
private def p578 : Dom 3 0 true := ⟨578,by decide⟩
private def p599 : Dom 3 0 true := ⟨599,by decide⟩
private def p602 : Dom 3 0 true := ⟨602,by decide⟩
private def p610 : Dom 3 0 true := ⟨610,by decide⟩
private def p637 : Dom 3 0 true := ⟨637,by decide⟩
private def p662 : Dom 3 0 true := ⟨662,by decide⟩
private def p669 : Dom 3 0 true := ⟨669,by decide⟩
private def p675 : Dom 3 0 true := ⟨675,by decide⟩
private def p686 : Dom 3 0 true := ⟨686,by decide⟩
private def p689 : Dom 3 0 true := ⟨689,by decide⟩
private def p694 : Dom 3 0 true := ⟨694,by decide⟩
private def p699 : Dom 3 0 true := ⟨699,by decide⟩
private def p722 : Dom 3 0 true := ⟨722,by decide⟩
private def p740 : Dom 3 0 true := ⟨740,by decide⟩
private def p756 : Dom 3 0 true := ⟨756,by decide⟩
private def p762 : Dom 3 0 true := ⟨762,by decide⟩
private def p767 : Dom 3 0 true := ⟨767,by decide⟩
private def p813 : Dom 3 0 true := ⟨813,by decide⟩
private def p817 : Dom 3 0 true := ⟨817,by decide⟩
private def p821 : Dom 3 0 true := ⟨821,by decide⟩
private def p838 : Dom 3 0 true := ⟨838,by decide⟩
private def p842 : Dom 3 0 true := ⟨842,by decide⟩
private def p850 : Dom 3 0 true := ⟨850,by decide⟩
private def p851 : Dom 3 0 true := ⟨851,by decide⟩
private def p865 : Dom 3 0 true := ⟨865,by decide⟩
private def p889 : Dom 3 0 true := ⟨889,by decide⟩
private def p902 : Dom 3 0 true := ⟨902,by decide⟩
private def p908 : Dom 3 0 true := ⟨908,by decide⟩
private def p911 : Dom 3 0 true := ⟨911,by decide⟩
private def p917 : Dom 3 0 true := ⟨917,by decide⟩
private def p927 : Dom 3 0 true := ⟨927,by decide⟩
private def p947 : Dom 3 0 true := ⟨947,by decide⟩
private def p965 : Dom 3 0 true := ⟨965,by decide⟩
private def p972 : Dom 3 0 true := ⟨972,by decide⟩
private def p973 : Dom 3 0 true := ⟨973,by decide⟩
private def p980 : Dom 3 0 true := ⟨980,by decide⟩
private def p993 : Dom 3 0 true := ⟨993,by decide⟩
private def p1007 : Dom 3 0 true := ⟨1007,by decide⟩
private def p1009 : Dom 3 0 true := ⟨1009,by decide⟩
private def p1017 : Dom 3 0 true := ⟨1017,by decide⟩
private def p1018 : Dom 3 0 true := ⟨1018,by decide⟩
private def blocks : List (Block (Dom 3 0 true)) := [
  [(p43,p53),(p559,p561)],
  [(p428,p459),(p902,p993)],
  [(p63,p497),(p578,p908)],
  [(p51,p503),(p573,p1017)],
  [(p161,p369),(p689,p865)],
  [(p33,p82),(p553,p602)],
  [(p39,p97),(p425,p495)],
  [(p57,p95),(p171,p205)],
  [(p323,p347),(p972,p980)],
  [(p213,p430),(p694,p973)],
  [(p70,p179),(p838,p947)],
  [(p166,p190),(p813,p821)],
  [(p599,p699),(p889,p917)],
  [(p121,p438),(p669,p850)],
  [(p335,p452),(p549,p686)],
  [(p236,p388),(p571,p851)],
  [(p47,p505),(p551,p1009)],
  [(p210,p231),(p662,p675)],
  [(p33,p185),(p610,p762)],
  [(p218,p458),(p767,p1007)],
  [(p83,p197),(p295,p433)],
  [(p247,p489),(p740,p1018)],
  [(p90,p450),(p722,p842)],
  [(p226,p467),(p756,p965)],
  [(p67,p417),(p637,p927)],
  [(p291,p413),(p817,p911)]]
theorem hard : HardOne (@project 3 0 true) (query 18) := by
  apply check_hard _ _ blocks <;> decide
end B301_18
end C03FiveFormal
