import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B321_9
private def p14 : Dom 3 2 true := ⟨14,by decide⟩
private def p35 : Dom 3 2 true := ⟨35,by decide⟩
private def p46 : Dom 3 2 true := ⟨46,by decide⟩
private def p50 : Dom 3 2 true := ⟨50,by decide⟩
private def p52 : Dom 3 2 true := ⟨52,by decide⟩
private def p54 : Dom 3 2 true := ⟨54,by decide⟩
private def p67 : Dom 3 2 true := ⟨67,by decide⟩
private def p71 : Dom 3 2 true := ⟨71,by decide⟩
private def p73 : Dom 3 2 true := ⟨73,by decide⟩
private def p84 : Dom 3 2 true := ⟨84,by decide⟩
private def p85 : Dom 3 2 true := ⟨85,by decide⟩
private def p102 : Dom 3 2 true := ⟨102,by decide⟩
private def p108 : Dom 3 2 true := ⟨108,by decide⟩
private def p132 : Dom 3 2 true := ⟨132,by decide⟩
private def p147 : Dom 3 2 true := ⟨147,by decide⟩
private def p157 : Dom 3 2 true := ⟨157,by decide⟩
private def p163 : Dom 3 2 true := ⟨163,by decide⟩
private def p170 : Dom 3 2 true := ⟨170,by decide⟩
private def p181 : Dom 3 2 true := ⟨181,by decide⟩
private def p195 : Dom 3 2 true := ⟨195,by decide⟩
private def p201 : Dom 3 2 true := ⟨201,by decide⟩
private def p226 : Dom 3 2 true := ⟨226,by decide⟩
private def p238 : Dom 3 2 true := ⟨238,by decide⟩
private def p249 : Dom 3 2 true := ⟨249,by decide⟩
private def p264 : Dom 3 2 true := ⟨264,by decide⟩
private def p271 : Dom 3 2 true := ⟨271,by decide⟩
private def p274 : Dom 3 2 true := ⟨274,by decide⟩
private def p275 : Dom 3 2 true := ⟨275,by decide⟩
private def p278 : Dom 3 2 true := ⟨278,by decide⟩
private def p291 : Dom 3 2 true := ⟨291,by decide⟩
private def p295 : Dom 3 2 true := ⟨295,by decide⟩
private def p302 : Dom 3 2 true := ⟨302,by decide⟩
private def p308 : Dom 3 2 true := ⟨308,by decide⟩
private def p319 : Dom 3 2 true := ⟨319,by decide⟩
private def p323 : Dom 3 2 true := ⟨323,by decide⟩
private def p332 : Dom 3 2 true := ⟨332,by decide⟩
private def p337 : Dom 3 2 true := ⟨337,by decide⟩
private def p340 : Dom 3 2 true := ⟨340,by decide⟩
private def p350 : Dom 3 2 true := ⟨350,by decide⟩
private def p367 : Dom 3 2 true := ⟨367,by decide⟩
private def p382 : Dom 3 2 true := ⟨382,by decide⟩
private def p388 : Dom 3 2 true := ⟨388,by decide⟩
private def p391 : Dom 3 2 true := ⟨391,by decide⟩
private def p400 : Dom 3 2 true := ⟨400,by decide⟩
private def p403 : Dom 3 2 true := ⟨403,by decide⟩
private def p419 : Dom 3 2 true := ⟨419,by decide⟩
private def p420 : Dom 3 2 true := ⟨420,by decide⟩
private def p424 : Dom 3 2 true := ⟨424,by decide⟩
private def p437 : Dom 3 2 true := ⟨437,by decide⟩
private def p446 : Dom 3 2 true := ⟨446,by decide⟩
private def p451 : Dom 3 2 true := ⟨451,by decide⟩
private def p457 : Dom 3 2 true := ⟨457,by decide⟩
private def p464 : Dom 3 2 true := ⟨464,by decide⟩
private def p470 : Dom 3 2 true := ⟨470,by decide⟩
private def p471 : Dom 3 2 true := ⟨471,by decide⟩
private def p476 : Dom 3 2 true := ⟨476,by decide⟩
private def p487 : Dom 3 2 true := ⟨487,by decide⟩
private def p493 : Dom 3 2 true := ⟨493,by decide⟩
private def p505 : Dom 3 2 true := ⟨505,by decide⟩
private def p506 : Dom 3 2 true := ⟨506,by decide⟩
private def p522 : Dom 3 2 true := ⟨522,by decide⟩
private def p532 : Dom 3 2 true := ⟨532,by decide⟩
private def p535 : Dom 3 2 true := ⟨535,by decide⟩
private def p552 : Dom 3 2 true := ⟨552,by decide⟩
private def p558 : Dom 3 2 true := ⟨558,by decide⟩
private def p560 : Dom 3 2 true := ⟨560,by decide⟩
private def p569 : Dom 3 2 true := ⟨569,by decide⟩
private def p573 : Dom 3 2 true := ⟨573,by decide⟩
private def p582 : Dom 3 2 true := ⟨582,by decide⟩
private def p597 : Dom 3 2 true := ⟨597,by decide⟩
private def p606 : Dom 3 2 true := ⟨606,by decide⟩
private def p623 : Dom 3 2 true := ⟨623,by decide⟩
private def p624 : Dom 3 2 true := ⟨624,by decide⟩
private def p648 : Dom 3 2 true := ⟨648,by decide⟩
private def p658 : Dom 3 2 true := ⟨658,by decide⟩
private def p685 : Dom 3 2 true := ⟨685,by decide⟩
private def p687 : Dom 3 2 true := ⟨687,by decide⟩
private def p695 : Dom 3 2 true := ⟨695,by decide⟩
private def p697 : Dom 3 2 true := ⟨697,by decide⟩
private def p713 : Dom 3 2 true := ⟨713,by decide⟩
private def p718 : Dom 3 2 true := ⟨718,by decide⟩
private def p721 : Dom 3 2 true := ⟨721,by decide⟩
private def p757 : Dom 3 2 true := ⟨757,by decide⟩
private def p758 : Dom 3 2 true := ⟨758,by decide⟩
private def p777 : Dom 3 2 true := ⟨777,by decide⟩
private def p788 : Dom 3 2 true := ⟨788,by decide⟩
private def p805 : Dom 3 2 true := ⟨805,by decide⟩
private def p814 : Dom 3 2 true := ⟨814,by decide⟩
private def p816 : Dom 3 2 true := ⟨816,by decide⟩
private def p829 : Dom 3 2 true := ⟨829,by decide⟩
private def p835 : Dom 3 2 true := ⟨835,by decide⟩
private def p838 : Dom 3 2 true := ⟨838,by decide⟩
private def p865 : Dom 3 2 true := ⟨865,by decide⟩
private def p866 : Dom 3 2 true := ⟨866,by decide⟩
private def p905 : Dom 3 2 true := ⟨905,by decide⟩
private def p913 : Dom 3 2 true := ⟨913,by decide⟩
private def p915 : Dom 3 2 true := ⟨915,by decide⟩
private def p929 : Dom 3 2 true := ⟨929,by decide⟩
private def p932 : Dom 3 2 true := ⟨932,by decide⟩
private def p943 : Dom 3 2 true := ⟨943,by decide⟩
private def p956 : Dom 3 2 true := ⟨956,by decide⟩
private def p964 : Dom 3 2 true := ⟨964,by decide⟩
private def p974 : Dom 3 2 true := ⟨974,by decide⟩
private def p989 : Dom 3 2 true := ⟨989,by decide⟩
private def p1000 : Dom 3 2 true := ⟨1000,by decide⟩
private def p1003 : Dom 3 2 true := ⟨1003,by decide⟩
private def blocks : List (Block (Dom 3 2 true)) := [
  [(p85,p181),(p558,p718)],
  [(p437,p451),(p788,p866)],
  [(p291,p464),(p814,p989)],
  [(p446,p505),(p905,p974)],
  [(p52,p238),(p350,p388)],
  [(p195,p249),(p471,p493)],
  [(p147,p403),(p687,p943)],
  [(p14,p275),(p532,p777)],
  [(p35,p73),(p419,p457)],
  [(p201,p323),(p695,p829)],
  [(p163,p319),(p573,p929)],
  [(p157,p337),(p624,p956)],
  [(p67,p302),(p713,p932)],
  [(p400,p476),(p697,p757)],
  [(p46,p274),(p685,p913)],
  [(p535,p623),(p915,p1003)],
  [(p102,p424),(p522,p964)],
  [(p424,p470),(p648,p758)],
  [(p271,p308),(p340,p367)],
  [(p382,p391),(p552,p721)],
  [(p170,p264),(p658,p816)],
  [(p226,p506),(p606,p838)],
  [(p54,p487),(p569,p1000)],
  [(p108,p132),(p332,p420)],
  [(p50,p84),(p805,p835)],
  [(p71,p278),(p560,p865)],
  [(p295,p308),(p582,p597)]]
theorem hard : HardOne (@project 3 2 true) (query 9) := by
  apply check_hard _ _ blocks <;> decide
end B321_9
namespace B321_18
private def p18 : Dom 3 2 true := ⟨18,by decide⟩
private def p21 : Dom 3 2 true := ⟨21,by decide⟩
private def p22 : Dom 3 2 true := ⟨22,by decide⟩
private def p35 : Dom 3 2 true := ⟨35,by decide⟩
private def p39 : Dom 3 2 true := ⟨39,by decide⟩
private def p59 : Dom 3 2 true := ⟨59,by decide⟩
private def p71 : Dom 3 2 true := ⟨71,by decide⟩
private def p77 : Dom 3 2 true := ⟨77,by decide⟩
private def p94 : Dom 3 2 true := ⟨94,by decide⟩
private def p97 : Dom 3 2 true := ⟨97,by decide⟩
private def p111 : Dom 3 2 true := ⟨111,by decide⟩
private def p115 : Dom 3 2 true := ⟨115,by decide⟩
private def p121 : Dom 3 2 true := ⟨121,by decide⟩
private def p133 : Dom 3 2 true := ⟨133,by decide⟩
private def p136 : Dom 3 2 true := ⟨136,by decide⟩
private def p139 : Dom 3 2 true := ⟨139,by decide⟩
private def p144 : Dom 3 2 true := ⟨144,by decide⟩
private def p145 : Dom 3 2 true := ⟨145,by decide⟩
private def p147 : Dom 3 2 true := ⟨147,by decide⟩
private def p156 : Dom 3 2 true := ⟨156,by decide⟩
private def p159 : Dom 3 2 true := ⟨159,by decide⟩
private def p200 : Dom 3 2 true := ⟨200,by decide⟩
private def p235 : Dom 3 2 true := ⟨235,by decide⟩
private def p243 : Dom 3 2 true := ⟨243,by decide⟩
private def p246 : Dom 3 2 true := ⟨246,by decide⟩
private def p249 : Dom 3 2 true := ⟨249,by decide⟩
private def p266 : Dom 3 2 true := ⟨266,by decide⟩
private def p270 : Dom 3 2 true := ⟨270,by decide⟩
private def p274 : Dom 3 2 true := ⟨274,by decide⟩
private def p279 : Dom 3 2 true := ⟨279,by decide⟩
private def p293 : Dom 3 2 true := ⟨293,by decide⟩
private def p326 : Dom 3 2 true := ⟨326,by decide⟩
private def p328 : Dom 3 2 true := ⟨328,by decide⟩
private def p333 : Dom 3 2 true := ⟨333,by decide⟩
private def p353 : Dom 3 2 true := ⟨353,by decide⟩
private def p367 : Dom 3 2 true := ⟨367,by decide⟩
private def p368 : Dom 3 2 true := ⟨368,by decide⟩
private def p388 : Dom 3 2 true := ⟨388,by decide⟩
private def p391 : Dom 3 2 true := ⟨391,by decide⟩
private def p395 : Dom 3 2 true := ⟨395,by decide⟩
private def p402 : Dom 3 2 true := ⟨402,by decide⟩
private def p403 : Dom 3 2 true := ⟨403,by decide⟩
private def p414 : Dom 3 2 true := ⟨414,by decide⟩
private def p422 : Dom 3 2 true := ⟨422,by decide⟩
private def p426 : Dom 3 2 true := ⟨426,by decide⟩
private def p432 : Dom 3 2 true := ⟨432,by decide⟩
private def p434 : Dom 3 2 true := ⟨434,by decide⟩
private def p451 : Dom 3 2 true := ⟨451,by decide⟩
private def p476 : Dom 3 2 true := ⟨476,by decide⟩
private def p493 : Dom 3 2 true := ⟨493,by decide⟩
private def p522 : Dom 3 2 true := ⟨522,by decide⟩
private def p524 : Dom 3 2 true := ⟨524,by decide⟩
private def p531 : Dom 3 2 true := ⟨531,by decide⟩
private def p533 : Dom 3 2 true := ⟨533,by decide⟩
private def p575 : Dom 3 2 true := ⟨575,by decide⟩
private def p578 : Dom 3 2 true := ⟨578,by decide⟩
private def p584 : Dom 3 2 true := ⟨584,by decide⟩
private def p603 : Dom 3 2 true := ⟨603,by decide⟩
private def p616 : Dom 3 2 true := ⟨616,by decide⟩
private def p619 : Dom 3 2 true := ⟨619,by decide⟩
private def p628 : Dom 3 2 true := ⟨628,by decide⟩
private def p637 : Dom 3 2 true := ⟨637,by decide⟩
private def p647 : Dom 3 2 true := ⟨647,by decide⟩
private def p648 : Dom 3 2 true := ⟨648,by decide⟩
private def p649 : Dom 3 2 true := ⟨649,by decide⟩
private def p670 : Dom 3 2 true := ⟨670,by decide⟩
private def p678 : Dom 3 2 true := ⟨678,by decide⟩
private def p697 : Dom 3 2 true := ⟨697,by decide⟩
private def p699 : Dom 3 2 true := ⟨699,by decide⟩
private def p706 : Dom 3 2 true := ⟨706,by decide⟩
private def p707 : Dom 3 2 true := ⟨707,by decide⟩
private def p719 : Dom 3 2 true := ⟨719,by decide⟩
private def p721 : Dom 3 2 true := ⟨721,by decide⟩
private def p726 : Dom 3 2 true := ⟨726,by decide⟩
private def p727 : Dom 3 2 true := ⟨727,by decide⟩
private def p737 : Dom 3 2 true := ⟨737,by decide⟩
private def p757 : Dom 3 2 true := ⟨757,by decide⟩
private def p776 : Dom 3 2 true := ⟨776,by decide⟩
private def p812 : Dom 3 2 true := ⟨812,by decide⟩
private def p827 : Dom 3 2 true := ⟨827,by decide⟩
private def p853 : Dom 3 2 true := ⟨853,by decide⟩
private def p862 : Dom 3 2 true := ⟨862,by decide⟩
private def p872 : Dom 3 2 true := ⟨872,by decide⟩
private def p880 : Dom 3 2 true := ⟨880,by decide⟩
private def p900 : Dom 3 2 true := ⟨900,by decide⟩
private def p907 : Dom 3 2 true := ⟨907,by decide⟩
private def p915 : Dom 3 2 true := ⟨915,by decide⟩
private def p924 : Dom 3 2 true := ⟨924,by decide⟩
private def p925 : Dom 3 2 true := ⟨925,by decide⟩
private def p936 : Dom 3 2 true := ⟨936,by decide⟩
private def p944 : Dom 3 2 true := ⟨944,by decide⟩
private def p946 : Dom 3 2 true := ⟨946,by decide⟩
private def p951 : Dom 3 2 true := ⟨951,by decide⟩
private def p962 : Dom 3 2 true := ⟨962,by decide⟩
private def p963 : Dom 3 2 true := ⟨963,by decide⟩
private def p969 : Dom 3 2 true := ⟨969,by decide⟩
private def p974 : Dom 3 2 true := ⟨974,by decide⟩
private def p976 : Dom 3 2 true := ⟨976,by decide⟩
private def p986 : Dom 3 2 true := ⟨986,by decide⟩
private def p987 : Dom 3 2 true := ⟨987,by decide⟩
private def p1005 : Dom 3 2 true := ⟨1005,by decide⟩
private def p1006 : Dom 3 2 true := ⟨1006,by decide⟩
private def p1014 : Dom 3 2 true := ⟨1014,by decide⟩
private def p1018 : Dom 3 2 true := ⟨1018,by decide⟩
private def blocks : List (Block (Dom 3 2 true)) := [
  [(p144,p451),(p719,p924)],
  [(p156,p368),(p727,p827)],
  [(p59,p136),(p533,p678)],
  [(p145,p434),(p637,p862)],
  [(p115,p402),(p524,p1005)],
  [(p328,p414),(p584,p670)],
  [(p147,p422),(p707,p1014)],
  [(p21,p246),(p270,p493)],
  [(p159,p326),(p619,p946)],
  [(p18,p367),(p647,p1018)],
  [(p133,p426),(p737,p974)],
  [(p77,p395),(p578,p900)],
  [(p22,p35),(p987,p1006)],
  [(p139,p274),(p522,p915)],
  [(p333,p403),(p853,p907)],
  [(p39,p432),(p699,p812)],
  [(p94,p111),(p648,p697)],
  [(p97,p121),(p872,p880)],
  [(p71,p388),(p531,p976)],
  [(p159,p391),(p706,p986)],
  [(p200,p476),(p649,p925)],
  [(p249,p353),(p603,p963)],
  [(p575,p757),(p776,p962)],
  [(p235,p243),(p936,p944)],
  [(p18,p266),(p721,p969)],
  [(p293,p391),(p628,p726)],
  [(p200,p279),(p616,p951)]]
theorem hard : HardOne (@project 3 2 true) (query 18) := by
  apply check_hard _ _ blocks <;> decide
end B321_18
end C03FiveFormal
