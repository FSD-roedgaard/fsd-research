import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B320_9
private def p7 : Dom 3 2 false := ⟨7,by decide⟩
private def p43 : Dom 3 2 false := ⟨43,by decide⟩
private def p58 : Dom 3 2 false := ⟨58,by decide⟩
private def p62 : Dom 3 2 false := ⟨62,by decide⟩
private def p69 : Dom 3 2 false := ⟨69,by decide⟩
private def p79 : Dom 3 2 false := ⟨79,by decide⟩
private def p88 : Dom 3 2 false := ⟨88,by decide⟩
private def p100 : Dom 3 2 false := ⟨100,by decide⟩
private def p103 : Dom 3 2 false := ⟨103,by decide⟩
private def p118 : Dom 3 2 false := ⟨118,by decide⟩
private def p142 : Dom 3 2 false := ⟨142,by decide⟩
private def p150 : Dom 3 2 false := ⟨150,by decide⟩
private def p151 : Dom 3 2 false := ⟨151,by decide⟩
private def p171 : Dom 3 2 false := ⟨171,by decide⟩
private def p203 : Dom 3 2 false := ⟨203,by decide⟩
private def p210 : Dom 3 2 false := ⟨210,by decide⟩
private def p227 : Dom 3 2 false := ⟨227,by decide⟩
private def p247 : Dom 3 2 false := ⟨247,by decide⟩
private def p256 : Dom 3 2 false := ⟨256,by decide⟩
private def p263 : Dom 3 2 false := ⟨263,by decide⟩
private def p287 : Dom 3 2 false := ⟨287,by decide⟩
private def p294 : Dom 3 2 false := ⟨294,by decide⟩
private def p299 : Dom 3 2 false := ⟨299,by decide⟩
private def p301 : Dom 3 2 false := ⟨301,by decide⟩
private def p344 : Dom 3 2 false := ⟨344,by decide⟩
private def p349 : Dom 3 2 false := ⟨349,by decide⟩
private def p370 : Dom 3 2 false := ⟨370,by decide⟩
private def p380 : Dom 3 2 false := ⟨380,by decide⟩
private def p386 : Dom 3 2 false := ⟨386,by decide⟩
private def p399 : Dom 3 2 false := ⟨399,by decide⟩
private def p406 : Dom 3 2 false := ⟨406,by decide⟩
private def p418 : Dom 3 2 false := ⟨418,by decide⟩
private def p425 : Dom 3 2 false := ⟨425,by decide⟩
private def p428 : Dom 3 2 false := ⟨428,by decide⟩
private def p436 : Dom 3 2 false := ⟨436,by decide⟩
private def p440 : Dom 3 2 false := ⟨440,by decide⟩
private def p467 : Dom 3 2 false := ⟨467,by decide⟩
private def p480 : Dom 3 2 false := ⟨480,by decide⟩
private def p489 : Dom 3 2 false := ⟨489,by decide⟩
private def p490 : Dom 3 2 false := ⟨490,by decide⟩
private def p492 : Dom 3 2 false := ⟨492,by decide⟩
private def p495 : Dom 3 2 false := ⟨495,by decide⟩
private def p504 : Dom 3 2 false := ⟨504,by decide⟩
private def p518 : Dom 3 2 false := ⟨518,by decide⟩
private def p519 : Dom 3 2 false := ⟨519,by decide⟩
private def p546 : Dom 3 2 false := ⟨546,by decide⟩
private def p553 : Dom 3 2 false := ⟨553,by decide⟩
private def p574 : Dom 3 2 false := ⟨574,by decide⟩
private def p586 : Dom 3 2 false := ⟨586,by decide⟩
private def p591 : Dom 3 2 false := ⟨591,by decide⟩
private def p594 : Dom 3 2 false := ⟨594,by decide⟩
private def p604 : Dom 3 2 false := ⟨604,by decide⟩
private def p615 : Dom 3 2 false := ⟨615,by decide⟩
private def p632 : Dom 3 2 false := ⟨632,by decide⟩
private def p635 : Dom 3 2 false := ⟨635,by decide⟩
private def p636 : Dom 3 2 false := ⟨636,by decide⟩
private def p641 : Dom 3 2 false := ⟨641,by decide⟩
private def p652 : Dom 3 2 false := ⟨652,by decide⟩
private def p654 : Dom 3 2 false := ⟨654,by decide⟩
private def p655 : Dom 3 2 false := ⟨655,by decide⟩
private def p663 : Dom 3 2 false := ⟨663,by decide⟩
private def p683 : Dom 3 2 false := ⟨683,by decide⟩
private def p689 : Dom 3 2 false := ⟨689,by decide⟩
private def p698 : Dom 3 2 false := ⟨698,by decide⟩
private def p703 : Dom 3 2 false := ⟨703,by decide⟩
private def p710 : Dom 3 2 false := ⟨710,by decide⟩
private def p722 : Dom 3 2 false := ⟨722,by decide⟩
private def p724 : Dom 3 2 false := ⟨724,by decide⟩
private def p725 : Dom 3 2 false := ⟨725,by decide⟩
private def p736 : Dom 3 2 false := ⟨736,by decide⟩
private def p742 : Dom 3 2 false := ⟨742,by decide⟩
private def p745 : Dom 3 2 false := ⟨745,by decide⟩
private def p771 : Dom 3 2 false := ⟨771,by decide⟩
private def p826 : Dom 3 2 false := ⟨826,by decide⟩
private def p828 : Dom 3 2 false := ⟨828,by decide⟩
private def p832 : Dom 3 2 false := ⟨832,by decide⟩
private def p837 : Dom 3 2 false := ⟨837,by decide⟩
private def p850 : Dom 3 2 false := ⟨850,by decide⟩
private def p860 : Dom 3 2 false := ⟨860,by decide⟩
private def p864 : Dom 3 2 false := ⟨864,by decide⟩
private def p868 : Dom 3 2 false := ⟨868,by decide⟩
private def p886 : Dom 3 2 false := ⟨886,by decide⟩
private def p895 : Dom 3 2 false := ⟨895,by decide⟩
private def p897 : Dom 3 2 false := ⟨897,by decide⟩
private def p899 : Dom 3 2 false := ⟨899,by decide⟩
private def p908 : Dom 3 2 false := ⟨908,by decide⟩
private def p911 : Dom 3 2 false := ⟨911,by decide⟩
private def p916 : Dom 3 2 false := ⟨916,by decide⟩
private def p917 : Dom 3 2 false := ⟨917,by decide⟩
private def p945 : Dom 3 2 false := ⟨945,by decide⟩
private def p947 : Dom 3 2 false := ⟨947,by decide⟩
private def p954 : Dom 3 2 false := ⟨954,by decide⟩
private def p957 : Dom 3 2 false := ⟨957,by decide⟩
private def p959 : Dom 3 2 false := ⟨959,by decide⟩
private def p967 : Dom 3 2 false := ⟨967,by decide⟩
private def p970 : Dom 3 2 false := ⟨970,by decide⟩
private def p981 : Dom 3 2 false := ⟨981,by decide⟩
private def p990 : Dom 3 2 false := ⟨990,by decide⟩
private def p992 : Dom 3 2 false := ⟨992,by decide⟩
private def p1016 : Dom 3 2 false := ⟨1016,by decide⟩
private def p1021 : Dom 3 2 false := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 3 2 false)) := [
  [(p299,p370),(p703,p742)],
  [(p591,p736),(p826,p917)],
  [(p7,p247),(p546,p722)],
  [(p142,p227),(p947,p990)],
  [(p62,p386),(p635,p967)],
  [(p69,p495),(p594,p1016)],
  [(p287,p301),(p850,p864)],
  [(p203,p406),(p663,p970)],
  [(p88,p380),(p683,p911)],
  [(p386,p467),(p553,p632)],
  [(p151,p399),(p636,p868)],
  [(p171,p301),(p519,p897)],
  [(p247,p287),(p724,p828)],
  [(p615,p652),(p895,p916)],
  [(p100,p349),(p698,p899)],
  [(p344,p480),(p837,p1021)],
  [(p210,p294),(p574,p970)],
  [(p103,p436),(p518,p981)],
  [(p655,p725),(p954,p992)],
  [(p418,p490),(p654,p710)],
  [(p58,p150),(p256,p428)],
  [(p492,p495),(p908,p911)],
  [(p263,p504),(p832,p959)],
  [(p79,p440),(p586,p957)],
  [(p604,p689),(p860,p945)],
  [(p43,p425),(p641,p771)],
  [(p118,p489),(p745,p886)]]
theorem hard : HardOne (@project 3 2 false) (query 9) := by
  apply check_hard _ _ blocks <;> decide
end B320_9
namespace B320_18
private def p6 : Dom 3 2 false := ⟨6,by decide⟩
private def p24 : Dom 3 2 false := ⟨24,by decide⟩
private def p43 : Dom 3 2 false := ⟨43,by decide⟩
private def p45 : Dom 3 2 false := ⟨45,by decide⟩
private def p88 : Dom 3 2 false := ⟨88,by decide⟩
private def p93 : Dom 3 2 false := ⟨93,by decide⟩
private def p105 : Dom 3 2 false := ⟨105,by decide⟩
private def p106 : Dom 3 2 false := ⟨106,by decide⟩
private def p113 : Dom 3 2 false := ⟨113,by decide⟩
private def p114 : Dom 3 2 false := ⟨114,by decide⟩
private def p141 : Dom 3 2 false := ⟨141,by decide⟩
private def p143 : Dom 3 2 false := ⟨143,by decide⟩
private def p150 : Dom 3 2 false := ⟨150,by decide⟩
private def p151 : Dom 3 2 false := ⟨151,by decide⟩
private def p171 : Dom 3 2 false := ⟨171,by decide⟩
private def p179 : Dom 3 2 false := ⟨179,by decide⟩
private def p198 : Dom 3 2 false := ⟨198,by decide⟩
private def p199 : Dom 3 2 false := ⟨199,by decide⟩
private def p222 : Dom 3 2 false := ⟨222,by decide⟩
private def p227 : Dom 3 2 false := ⟨227,by decide⟩
private def p239 : Dom 3 2 false := ⟨239,by decide⟩
private def p260 : Dom 3 2 false := ⟨260,by decide⟩
private def p263 : Dom 3 2 false := ⟨263,by decide⟩
private def p280 : Dom 3 2 false := ⟨280,by decide⟩
private def p282 : Dom 3 2 false := ⟨282,by decide⟩
private def p284 : Dom 3 2 false := ⟨284,by decide⟩
private def p286 : Dom 3 2 false := ⟨286,by decide⟩
private def p309 : Dom 3 2 false := ⟨309,by decide⟩
private def p318 : Dom 3 2 false := ⟨318,by decide⟩
private def p324 : Dom 3 2 false := ⟨324,by decide⟩
private def p338 : Dom 3 2 false := ⟨338,by decide⟩
private def p342 : Dom 3 2 false := ⟨342,by decide⟩
private def p343 : Dom 3 2 false := ⟨343,by decide⟩
private def p344 : Dom 3 2 false := ⟨344,by decide⟩
private def p355 : Dom 3 2 false := ⟨355,by decide⟩
private def p384 : Dom 3 2 false := ⟨384,by decide⟩
private def p409 : Dom 3 2 false := ⟨409,by decide⟩
private def p410 : Dom 3 2 false := ⟨410,by decide⟩
private def p411 : Dom 3 2 false := ⟨411,by decide⟩
private def p427 : Dom 3 2 false := ⟨427,by decide⟩
private def p454 : Dom 3 2 false := ⟨454,by decide⟩
private def p455 : Dom 3 2 false := ⟨455,by decide⟩
private def p458 : Dom 3 2 false := ⟨458,by decide⟩
private def p459 : Dom 3 2 false := ⟨459,by decide⟩
private def p466 : Dom 3 2 false := ⟨466,by decide⟩
private def p479 : Dom 3 2 false := ⟨479,by decide⟩
private def p503 : Dom 3 2 false := ⟨503,by decide⟩
private def p513 : Dom 3 2 false := ⟨513,by decide⟩
private def p519 : Dom 3 2 false := ⟨519,by decide⟩
private def p539 : Dom 3 2 false := ⟨539,by decide⟩
private def p543 : Dom 3 2 false := ⟨543,by decide⟩
private def p544 : Dom 3 2 false := ⟨544,by decide⟩
private def p548 : Dom 3 2 false := ⟨548,by decide⟩
private def p557 : Dom 3 2 false := ⟨557,by decide⟩
private def p559 : Dom 3 2 false := ⟨559,by decide⟩
private def p567 : Dom 3 2 false := ⟨567,by decide⟩
private def p591 : Dom 3 2 false := ⟨591,by decide⟩
private def p600 : Dom 3 2 false := ⟨600,by decide⟩
private def p608 : Dom 3 2 false := ⟨608,by decide⟩
private def p617 : Dom 3 2 false := ⟨617,by decide⟩
private def p635 : Dom 3 2 false := ⟨635,by decide⟩
private def p636 : Dom 3 2 false := ⟨636,by decide⟩
private def p640 : Dom 3 2 false := ⟨640,by decide⟩
private def p641 : Dom 3 2 false := ⟨641,by decide⟩
private def p642 : Dom 3 2 false := ⟨642,by decide⟩
private def p660 : Dom 3 2 false := ⟨660,by decide⟩
private def p664 : Dom 3 2 false := ⟨664,by decide⟩
private def p686 : Dom 3 2 false := ⟨686,by decide⟩
private def p692 : Dom 3 2 false := ⟨692,by decide⟩
private def p696 : Dom 3 2 false := ⟨696,by decide⟩
private def p714 : Dom 3 2 false := ⟨714,by decide⟩
private def p716 : Dom 3 2 false := ⟨716,by decide⟩
private def p717 : Dom 3 2 false := ⟨717,by decide⟩
private def p722 : Dom 3 2 false := ⟨722,by decide⟩
private def p723 : Dom 3 2 false := ⟨723,by decide⟩
private def p725 : Dom 3 2 false := ⟨725,by decide⟩
private def p736 : Dom 3 2 false := ⟨736,by decide⟩
private def p739 : Dom 3 2 false := ⟨739,by decide⟩
private def p763 : Dom 3 2 false := ⟨763,by decide⟩
private def p775 : Dom 3 2 false := ⟨775,by decide⟩
private def p798 : Dom 3 2 false := ⟨798,by decide⟩
private def p802 : Dom 3 2 false := ⟨802,by decide⟩
private def p804 : Dom 3 2 false := ⟨804,by decide⟩
private def p830 : Dom 3 2 false := ⟨830,by decide⟩
private def p832 : Dom 3 2 false := ⟨832,by decide⟩
private def p833 : Dom 3 2 false := ⟨833,by decide⟩
private def p843 : Dom 3 2 false := ⟨843,by decide⟩
private def p851 : Dom 3 2 false := ⟨851,by decide⟩
private def p854 : Dom 3 2 false := ⟨854,by decide⟩
private def p857 : Dom 3 2 false := ⟨857,by decide⟩
private def p874 : Dom 3 2 false := ⟨874,by decide⟩
private def p881 : Dom 3 2 false := ⟨881,by decide⟩
private def p899 : Dom 3 2 false := ⟨899,by decide⟩
private def p910 : Dom 3 2 false := ⟨910,by decide⟩
private def p918 : Dom 3 2 false := ⟨918,by decide⟩
private def p919 : Dom 3 2 false := ⟨919,by decide⟩
private def p959 : Dom 3 2 false := ⟨959,by decide⟩
private def p966 : Dom 3 2 false := ⟨966,by decide⟩
private def p985 : Dom 3 2 false := ⟨985,by decide⟩
private def p990 : Dom 3 2 false := ⟨990,by decide⟩
private def p1001 : Dom 3 2 false := ⟨1001,by decide⟩
private def p1004 : Dom 3 2 false := ⟨1004,by decide⟩
private def blocks : List (Block (Dom 3 2 false)) := [
  [(p150,p409),(p739,p1004)],
  [(p343,p458),(p543,p642)],
  [(p88,p309),(p722,p959)],
  [(p260,p286),(p557,p567)],
  [(p284,p466),(p832,p910)],
  [(p151,p459),(p714,p918)],
  [(p105,p113),(p640,p664)],
  [(p106,p411),(p559,p990)],
  [(p114,p143),(p874,p919)],
  [(p263,p384),(p636,p763)],
  [(p239,p427),(p608,p804)],
  [(p519,p544),(p854,p881)],
  [(p45,p179),(p344,p454)],
  [(p199,p222),(p775,p798)],
  [(p93,p282),(p641,p966)],
  [(p513,p591),(p686,p736)],
  [(p141,p410),(p660,p899)],
  [(p455,p479),(p843,p851)],
  [(p24,p503),(p717,p802)],
  [(p43,p318),(p716,p985)],
  [(p6,p355),(p548,p833)],
  [(p227,p338),(p600,p1001)],
  [(p171,p198),(p696,p725)],
  [(p141,p280),(p539,p910)],
  [(p692,p723),(p830,p857)],
  [(p324,p342),(p617,p635)]]
theorem hard : HardOne (@project 3 2 false) (query 18) := by
  apply check_hard _ _ blocks <;> decide
end B320_18
end C03FiveFormal
