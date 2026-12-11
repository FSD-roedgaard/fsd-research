import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B411_3
private def p19 : Dom 4 1 true := ⟨19,by decide⟩
private def p45 : Dom 4 1 true := ⟨45,by decide⟩
private def p52 : Dom 4 1 true := ⟨52,by decide⟩
private def p58 : Dom 4 1 true := ⟨58,by decide⟩
private def p62 : Dom 4 1 true := ⟨62,by decide⟩
private def p67 : Dom 4 1 true := ⟨67,by decide⟩
private def p71 : Dom 4 1 true := ⟨71,by decide⟩
private def p75 : Dom 4 1 true := ⟨75,by decide⟩
private def p84 : Dom 4 1 true := ⟨84,by decide⟩
private def p93 : Dom 4 1 true := ⟨93,by decide⟩
private def p101 : Dom 4 1 true := ⟨101,by decide⟩
private def p109 : Dom 4 1 true := ⟨109,by decide⟩
private def p112 : Dom 4 1 true := ⟨112,by decide⟩
private def p133 : Dom 4 1 true := ⟨133,by decide⟩
private def p144 : Dom 4 1 true := ⟨144,by decide⟩
private def p178 : Dom 4 1 true := ⟨178,by decide⟩
private def p184 : Dom 4 1 true := ⟨184,by decide⟩
private def p186 : Dom 4 1 true := ⟨186,by decide⟩
private def p189 : Dom 4 1 true := ⟨189,by decide⟩
private def p191 : Dom 4 1 true := ⟨191,by decide⟩
private def p196 : Dom 4 1 true := ⟨196,by decide⟩
private def p216 : Dom 4 1 true := ⟨216,by decide⟩
private def p228 : Dom 4 1 true := ⟨228,by decide⟩
private def p248 : Dom 4 1 true := ⟨248,by decide⟩
private def p251 : Dom 4 1 true := ⟨251,by decide⟩
private def p268 : Dom 4 1 true := ⟨268,by decide⟩
private def p291 : Dom 4 1 true := ⟨291,by decide⟩
private def p295 : Dom 4 1 true := ⟨295,by decide⟩
private def p304 : Dom 4 1 true := ⟨304,by decide⟩
private def p310 : Dom 4 1 true := ⟨310,by decide⟩
private def p328 : Dom 4 1 true := ⟨328,by decide⟩
private def p336 : Dom 4 1 true := ⟨336,by decide⟩
private def p346 : Dom 4 1 true := ⟨346,by decide⟩
private def p350 : Dom 4 1 true := ⟨350,by decide⟩
private def p358 : Dom 4 1 true := ⟨358,by decide⟩
private def p364 : Dom 4 1 true := ⟨364,by decide⟩
private def p391 : Dom 4 1 true := ⟨391,by decide⟩
private def p393 : Dom 4 1 true := ⟨393,by decide⟩
private def p401 : Dom 4 1 true := ⟨401,by decide⟩
private def p402 : Dom 4 1 true := ⟨402,by decide⟩
private def p412 : Dom 4 1 true := ⟨412,by decide⟩
private def p420 : Dom 4 1 true := ⟨420,by decide⟩
private def p444 : Dom 4 1 true := ⟨444,by decide⟩
private def p450 : Dom 4 1 true := ⟨450,by decide⟩
private def p456 : Dom 4 1 true := ⟨456,by decide⟩
private def p464 : Dom 4 1 true := ⟨464,by decide⟩
private def p465 : Dom 4 1 true := ⟨465,by decide⟩
private def p471 : Dom 4 1 true := ⟨471,by decide⟩
private def p477 : Dom 4 1 true := ⟨477,by decide⟩
private def p481 : Dom 4 1 true := ⟨481,by decide⟩
private def p482 : Dom 4 1 true := ⟨482,by decide⟩
private def p496 : Dom 4 1 true := ⟨496,by decide⟩
private def p532 : Dom 4 1 true := ⟨532,by decide⟩
private def p533 : Dom 4 1 true := ⟨533,by decide⟩
private def p534 : Dom 4 1 true := ⟨534,by decide⟩
private def p535 : Dom 4 1 true := ⟨535,by decide⟩
private def p536 : Dom 4 1 true := ⟨536,by decide⟩
private def p537 : Dom 4 1 true := ⟨537,by decide⟩
private def p547 : Dom 4 1 true := ⟨547,by decide⟩
private def p570 : Dom 4 1 true := ⟨570,by decide⟩
private def p583 : Dom 4 1 true := ⟨583,by decide⟩
private def p605 : Dom 4 1 true := ⟨605,by decide⟩
private def p618 : Dom 4 1 true := ⟨618,by decide⟩
private def p624 : Dom 4 1 true := ⟨624,by decide⟩
private def p627 : Dom 4 1 true := ⟨627,by decide⟩
private def p639 : Dom 4 1 true := ⟨639,by decide⟩
private def p644 : Dom 4 1 true := ⟨644,by decide⟩
private def p656 : Dom 4 1 true := ⟨656,by decide⟩
private def p658 : Dom 4 1 true := ⟨658,by decide⟩
private def p678 : Dom 4 1 true := ⟨678,by decide⟩
private def p681 : Dom 4 1 true := ⟨681,by decide⟩
private def p721 : Dom 4 1 true := ⟨721,by decide⟩
private def p726 : Dom 4 1 true := ⟨726,by decide⟩
private def p734 : Dom 4 1 true := ⟨734,by decide⟩
private def p748 : Dom 4 1 true := ⟨748,by decide⟩
private def p763 : Dom 4 1 true := ⟨763,by decide⟩
private def p781 : Dom 4 1 true := ⟨781,by decide⟩
private def p783 : Dom 4 1 true := ⟨783,by decide⟩
private def p784 : Dom 4 1 true := ⟨784,by decide⟩
private def p816 : Dom 4 1 true := ⟨816,by decide⟩
private def p831 : Dom 4 1 true := ⟨831,by decide⟩
private def p838 : Dom 4 1 true := ⟨838,by decide⟩
private def p841 : Dom 4 1 true := ⟨841,by decide⟩
private def p852 : Dom 4 1 true := ⟨852,by decide⟩
private def p862 : Dom 4 1 true := ⟨862,by decide⟩
private def p870 : Dom 4 1 true := ⟨870,by decide⟩
private def p875 : Dom 4 1 true := ⟨875,by decide⟩
private def p876 : Dom 4 1 true := ⟨876,by decide⟩
private def p880 : Dom 4 1 true := ⟨880,by decide⟩
private def p883 : Dom 4 1 true := ⟨883,by decide⟩
private def p887 : Dom 4 1 true := ⟨887,by decide⟩
private def p914 : Dom 4 1 true := ⟨914,by decide⟩
private def p925 : Dom 4 1 true := ⟨925,by decide⟩
private def p926 : Dom 4 1 true := ⟨926,by decide⟩
private def p927 : Dom 4 1 true := ⟨927,by decide⟩
private def p931 : Dom 4 1 true := ⟨931,by decide⟩
private def p941 : Dom 4 1 true := ⟨941,by decide⟩
private def p946 : Dom 4 1 true := ⟨946,by decide⟩
private def p963 : Dom 4 1 true := ⟨963,by decide⟩
private def p968 : Dom 4 1 true := ⟨968,by decide⟩
private def p982 : Dom 4 1 true := ⟨982,by decide⟩
private def p986 : Dom 4 1 true := ⟨986,by decide⟩
private def p989 : Dom 4 1 true := ⟨989,by decide⟩
private def p996 : Dom 4 1 true := ⟨996,by decide⟩
private def p1014 : Dom 4 1 true := ⟨1014,by decide⟩
private def p1017 : Dom 4 1 true := ⟨1017,by decide⟩
private def blocks : List (Block (Dom 4 1 true)) := [
  [(p186,p450),(p532,p876)],
  [(p412,p482),(p781,p883)],
  [(p196,p477),(p639,p870)],
  [(p444,p471),(p656,p763)],
  [(p144,p328),(p618,p946)],
  [(p393,p420),(p838,p875)],
  [(p291,p310),(p968,p989)],
  [(p536,p605),(p681,p748)],
  [(p191,p481),(p644,p986)],
  [(p534,p624),(p927,p1017)],
  [(p52,p336),(p570,p862)],
  [(p67,p133),(p535,p721)],
  [(p251,p401),(p547,p841)],
  [(p178,p189),(p914,p925)],
  [(p533,p678),(p880,p963)],
  [(p216,p346),(p658,p784)],
  [(p112,p465),(p726,p887)],
  [(p75,p364),(p627,p852)],
  [(p67,p304),(p734,p941)],
  [(p45,p228),(p831,p1014)],
  [(p19,p84),(p931,p996)],
  [(p62,p71),(p295,p350)],
  [(p358,p456),(p816,p926)],
  [(p101,p248),(p268,p401)],
  [(p184,p496),(p583,p783)],
  [(p93,p402),(p537,p982)],
  [(p58,p109),(p391,p464)]]
theorem hard : HardOne (@project 4 1 true) (query 3) := by
  apply check_hard _ _ blocks <;> decide
end B411_3
namespace B411_21
private def p20 : Dom 4 1 true := ⟨20,by decide⟩
private def p21 : Dom 4 1 true := ⟨21,by decide⟩
private def p23 : Dom 4 1 true := ⟨23,by decide⟩
private def p28 : Dom 4 1 true := ⟨28,by decide⟩
private def p41 : Dom 4 1 true := ⟨41,by decide⟩
private def p48 : Dom 4 1 true := ⟨48,by decide⟩
private def p56 : Dom 4 1 true := ⟨56,by decide⟩
private def p60 : Dom 4 1 true := ⟨60,by decide⟩
private def p74 : Dom 4 1 true := ⟨74,by decide⟩
private def p75 : Dom 4 1 true := ⟨75,by decide⟩
private def p78 : Dom 4 1 true := ⟨78,by decide⟩
private def p81 : Dom 4 1 true := ⟨81,by decide⟩
private def p93 : Dom 4 1 true := ⟨93,by decide⟩
private def p116 : Dom 4 1 true := ⟨116,by decide⟩
private def p119 : Dom 4 1 true := ⟨119,by decide⟩
private def p144 : Dom 4 1 true := ⟨144,by decide⟩
private def p146 : Dom 4 1 true := ⟨146,by decide⟩
private def p154 : Dom 4 1 true := ⟨154,by decide⟩
private def p155 : Dom 4 1 true := ⟨155,by decide⟩
private def p166 : Dom 4 1 true := ⟨166,by decide⟩
private def p174 : Dom 4 1 true := ⟨174,by decide⟩
private def p195 : Dom 4 1 true := ⟨195,by decide⟩
private def p202 : Dom 4 1 true := ⟨202,by decide⟩
private def p245 : Dom 4 1 true := ⟨245,by decide⟩
private def p246 : Dom 4 1 true := ⟨246,by decide⟩
private def p254 : Dom 4 1 true := ⟨254,by decide⟩
private def p270 : Dom 4 1 true := ⟨270,by decide⟩
private def p275 : Dom 4 1 true := ⟨275,by decide⟩
private def p317 : Dom 4 1 true := ⟨317,by decide⟩
private def p326 : Dom 4 1 true := ⟨326,by decide⟩
private def p346 : Dom 4 1 true := ⟨346,by decide⟩
private def p358 : Dom 4 1 true := ⟨358,by decide⟩
private def p363 : Dom 4 1 true := ⟨363,by decide⟩
private def p364 : Dom 4 1 true := ⟨364,by decide⟩
private def p371 : Dom 4 1 true := ⟨371,by decide⟩
private def p381 : Dom 4 1 true := ⟨381,by decide⟩
private def p394 : Dom 4 1 true := ⟨394,by decide⟩
private def p395 : Dom 4 1 true := ⟨395,by decide⟩
private def p400 : Dom 4 1 true := ⟨400,by decide⟩
private def p414 : Dom 4 1 true := ⟨414,by decide⟩
private def p422 : Dom 4 1 true := ⟨422,by decide⟩
private def p439 : Dom 4 1 true := ⟨439,by decide⟩
private def p443 : Dom 4 1 true := ⟨443,by decide⟩
private def p453 : Dom 4 1 true := ⟨453,by decide⟩
private def p457 : Dom 4 1 true := ⟨457,by decide⟩
private def p477 : Dom 4 1 true := ⟨477,by decide⟩
private def p487 : Dom 4 1 true := ⟨487,by decide⟩
private def p488 : Dom 4 1 true := ⟨488,by decide⟩
private def p496 : Dom 4 1 true := ⟨496,by decide⟩
private def p501 : Dom 4 1 true := ⟨501,by decide⟩
private def p528 : Dom 4 1 true := ⟨528,by decide⟩
private def p530 : Dom 4 1 true := ⟨530,by decide⟩
private def p532 : Dom 4 1 true := ⟨532,by decide⟩
private def p538 : Dom 4 1 true := ⟨538,by decide⟩
private def p539 : Dom 4 1 true := ⟨539,by decide⟩
private def p543 : Dom 4 1 true := ⟨543,by decide⟩
private def p547 : Dom 4 1 true := ⟨547,by decide⟩
private def p551 : Dom 4 1 true := ⟨551,by decide⟩
private def p574 : Dom 4 1 true := ⟨574,by decide⟩
private def p579 : Dom 4 1 true := ⟨579,by decide⟩
private def p600 : Dom 4 1 true := ⟨600,by decide⟩
private def p610 : Dom 4 1 true := ⟨610,by decide⟩
private def p613 : Dom 4 1 true := ⟨613,by decide⟩
private def p617 : Dom 4 1 true := ⟨617,by decide⟩
private def p624 : Dom 4 1 true := ⟨624,by decide⟩
private def p632 : Dom 4 1 true := ⟨632,by decide⟩
private def p645 : Dom 4 1 true := ⟨645,by decide⟩
private def p654 : Dom 4 1 true := ⟨654,by decide⟩
private def p655 : Dom 4 1 true := ⟨655,by decide⟩
private def p656 : Dom 4 1 true := ⟨656,by decide⟩
private def p659 : Dom 4 1 true := ⟨659,by decide⟩
private def p675 : Dom 4 1 true := ⟨675,by decide⟩
private def p678 : Dom 4 1 true := ⟨678,by decide⟩
private def p690 : Dom 4 1 true := ⟨690,by decide⟩
private def p708 : Dom 4 1 true := ⟨708,by decide⟩
private def p709 : Dom 4 1 true := ⟨709,by decide⟩
private def p717 : Dom 4 1 true := ⟨717,by decide⟩
private def p720 : Dom 4 1 true := ⟨720,by decide⟩
private def p728 : Dom 4 1 true := ⟨728,by decide⟩
private def p743 : Dom 4 1 true := ⟨743,by decide⟩
private def p746 : Dom 4 1 true := ⟨746,by decide⟩
private def p748 : Dom 4 1 true := ⟨748,by decide⟩
private def p752 : Dom 4 1 true := ⟨752,by decide⟩
private def p760 : Dom 4 1 true := ⟨760,by decide⟩
private def p777 : Dom 4 1 true := ⟨777,by decide⟩
private def p786 : Dom 4 1 true := ⟨786,by decide⟩
private def p820 : Dom 4 1 true := ⟨820,by decide⟩
private def p827 : Dom 4 1 true := ⟨827,by decide⟩
private def p841 : Dom 4 1 true := ⟨841,by decide⟩
private def p852 : Dom 4 1 true := ⟨852,by decide⟩
private def p862 : Dom 4 1 true := ⟨862,by decide⟩
private def p863 : Dom 4 1 true := ⟨863,by decide⟩
private def p870 : Dom 4 1 true := ⟨870,by decide⟩
private def p876 : Dom 4 1 true := ⟨876,by decide⟩
private def p879 : Dom 4 1 true := ⟨879,by decide⟩
private def p883 : Dom 4 1 true := ⟨883,by decide⟩
private def p887 : Dom 4 1 true := ⟨887,by decide⟩
private def p927 : Dom 4 1 true := ⟨927,by decide⟩
private def p931 : Dom 4 1 true := ⟨931,by decide⟩
private def p936 : Dom 4 1 true := ⟨936,by decide⟩
private def p944 : Dom 4 1 true := ⟨944,by decide⟩
private def p949 : Dom 4 1 true := ⟨949,by decide⟩
private def p953 : Dom 4 1 true := ⟨953,by decide⟩
private def p958 : Dom 4 1 true := ⟨958,by decide⟩
private def p986 : Dom 4 1 true := ⟨986,by decide⟩
private def p987 : Dom 4 1 true := ⟨987,by decide⟩
private def blocks : List (Block (Dom 4 1 true)) := [
  [(p41,p346),(p720,p931)],
  [(p146,p174),(p457,p501)],
  [(p532,p579),(p659,p708)],
  [(p610,p654),(p883,p927)],
  [(p75,p166),(p358,p395)],
  [(p422,p439),(p675,p690)],
  [(p538,p632),(p953,p987)],
  [(p21,p155),(p617,p743)],
  [(p20,p119),(p655,p748)],
  [(p154,p245),(p645,p746)],
  [(p56,p74),(p936,p986)],
  [(p60,p371),(p539,p852)],
  [(p144,p364),(p656,p876)],
  [(p477,p488),(p530,p551)],
  [(p202,p381),(p728,p879)],
  [(p275,p453),(p624,p678)],
  [(p195,p254),(p717,p752)],
  [(p28,p443),(p760,p863)],
  [(p487,p496),(p841,p862)],
  [(p246,p414),(p543,p887)],
  [(p48,p326),(p528,p870)],
  [(p81,p317),(p600,p820)],
  [(p363,p400),(p574,p709)],
  [(p93,p116),(p786,p827)],
  [(p270,p439),(p777,p944)],
  [(p23,p394),(p547,p958)],
  [(p78,p414),(p613,p949)]]
theorem hard : HardOne (@project 4 1 true) (query 21) := by
  apply check_hard _ _ blocks <;> decide
end B411_21
end C03FiveFormal
