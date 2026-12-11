import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B200_5
private def p5 : Dom 2 0 false := ⟨5,by decide⟩
private def p10 : Dom 2 0 false := ⟨10,by decide⟩
private def p13 : Dom 2 0 false := ⟨13,by decide⟩
private def p15 : Dom 2 0 false := ⟨15,by decide⟩
private def p19 : Dom 2 0 false := ⟨19,by decide⟩
private def p21 : Dom 2 0 false := ⟨21,by decide⟩
private def p28 : Dom 2 0 false := ⟨28,by decide⟩
private def p46 : Dom 2 0 false := ⟨46,by decide⟩
private def p50 : Dom 2 0 false := ⟨50,by decide⟩
private def p69 : Dom 2 0 false := ⟨69,by decide⟩
private def p72 : Dom 2 0 false := ⟨72,by decide⟩
private def p77 : Dom 2 0 false := ⟨77,by decide⟩
private def p93 : Dom 2 0 false := ⟨93,by decide⟩
private def p111 : Dom 2 0 false := ⟨111,by decide⟩
private def p168 : Dom 2 0 false := ⟨168,by decide⟩
private def p176 : Dom 2 0 false := ⟨176,by decide⟩
private def p186 : Dom 2 0 false := ⟨186,by decide⟩
private def p190 : Dom 2 0 false := ⟨190,by decide⟩
private def p200 : Dom 2 0 false := ⟨200,by decide⟩
private def p216 : Dom 2 0 false := ⟨216,by decide⟩
private def p221 : Dom 2 0 false := ⟨221,by decide⟩
private def p239 : Dom 2 0 false := ⟨239,by decide⟩
private def p244 : Dom 2 0 false := ⟨244,by decide⟩
private def p263 : Dom 2 0 false := ⟨263,by decide⟩
private def p266 : Dom 2 0 false := ⟨266,by decide⟩
private def p269 : Dom 2 0 false := ⟨269,by decide⟩
private def p273 : Dom 2 0 false := ⟨273,by decide⟩
private def p275 : Dom 2 0 false := ⟨275,by decide⟩
private def p294 : Dom 2 0 false := ⟨294,by decide⟩
private def p314 : Dom 2 0 false := ⟨314,by decide⟩
private def p329 : Dom 2 0 false := ⟨329,by decide⟩
private def p337 : Dom 2 0 false := ⟨337,by decide⟩
private def p340 : Dom 2 0 false := ⟨340,by decide⟩
private def p356 : Dom 2 0 false := ⟨356,by decide⟩
private def p379 : Dom 2 0 false := ⟨379,by decide⟩
private def p387 : Dom 2 0 false := ⟨387,by decide⟩
private def p394 : Dom 2 0 false := ⟨394,by decide⟩
private def p397 : Dom 2 0 false := ⟨397,by decide⟩
private def p418 : Dom 2 0 false := ⟨418,by decide⟩
private def p422 : Dom 2 0 false := ⟨422,by decide⟩
private def p440 : Dom 2 0 false := ⟨440,by decide⟩
private def p442 : Dom 2 0 false := ⟨442,by decide⟩
private def p449 : Dom 2 0 false := ⟨449,by decide⟩
private def p452 : Dom 2 0 false := ⟨452,by decide⟩
private def p461 : Dom 2 0 false := ⟨461,by decide⟩
private def p468 : Dom 2 0 false := ⟨468,by decide⟩
private def p487 : Dom 2 0 false := ⟨487,by decide⟩
private def p496 : Dom 2 0 false := ⟨496,by decide⟩
private def p515 : Dom 2 0 false := ⟨515,by decide⟩
private def p516 : Dom 2 0 false := ⟨516,by decide⟩
private def p517 : Dom 2 0 false := ⟨517,by decide⟩
private def p518 : Dom 2 0 false := ⟨518,by decide⟩
private def p522 : Dom 2 0 false := ⟨522,by decide⟩
private def p529 : Dom 2 0 false := ⟨529,by decide⟩
private def p536 : Dom 2 0 false := ⟨536,by decide⟩
private def p543 : Dom 2 0 false := ⟨543,by decide⟩
private def p544 : Dom 2 0 false := ⟨544,by decide⟩
private def p554 : Dom 2 0 false := ⟨554,by decide⟩
private def p568 : Dom 2 0 false := ⟨568,by decide⟩
private def p574 : Dom 2 0 false := ⟨574,by decide⟩
private def p585 : Dom 2 0 false := ⟨585,by decide⟩
private def p589 : Dom 2 0 false := ⟨589,by decide⟩
private def p639 : Dom 2 0 false := ⟨639,by decide⟩
private def p641 : Dom 2 0 false := ⟨641,by decide⟩
private def p642 : Dom 2 0 false := ⟨642,by decide⟩
private def p644 : Dom 2 0 false := ⟨644,by decide⟩
private def p647 : Dom 2 0 false := ⟨647,by decide⟩
private def p650 : Dom 2 0 false := ⟨650,by decide⟩
private def p652 : Dom 2 0 false := ⟨652,by decide⟩
private def p657 : Dom 2 0 false := ⟨657,by decide⟩
private def p666 : Dom 2 0 false := ⟨666,by decide⟩
private def p667 : Dom 2 0 false := ⟨667,by decide⟩
private def p669 : Dom 2 0 false := ⟨669,by decide⟩
private def p671 : Dom 2 0 false := ⟨671,by decide⟩
private def p672 : Dom 2 0 false := ⟨672,by decide⟩
private def p674 : Dom 2 0 false := ⟨674,by decide⟩
private def p696 : Dom 2 0 false := ⟨696,by decide⟩
private def p717 : Dom 2 0 false := ⟨717,by decide⟩
private def p724 : Dom 2 0 false := ⟨724,by decide⟩
private def p733 : Dom 2 0 false := ⟨733,by decide⟩
private def p740 : Dom 2 0 false := ⟨740,by decide⟩
private def p743 : Dom 2 0 false := ⟨743,by decide⟩
private def p763 : Dom 2 0 false := ⟨763,by decide⟩
private def p767 : Dom 2 0 false := ⟨767,by decide⟩
private def p770 : Dom 2 0 false := ⟨770,by decide⟩
private def p771 : Dom 2 0 false := ⟨771,by decide⟩
private def p774 : Dom 2 0 false := ⟨774,by decide⟩
private def p792 : Dom 2 0 false := ⟨792,by decide⟩
private def p804 : Dom 2 0 false := ⟨804,by decide⟩
private def p810 : Dom 2 0 false := ⟨810,by decide⟩
private def p818 : Dom 2 0 false := ⟨818,by decide⟩
private def p836 : Dom 2 0 false := ⟨836,by decide⟩
private def p841 : Dom 2 0 false := ⟨841,by decide⟩
private def p861 : Dom 2 0 false := ⟨861,by decide⟩
private def p864 : Dom 2 0 false := ⟨864,by decide⟩
private def p871 : Dom 2 0 false := ⟨871,by decide⟩
private def p891 : Dom 2 0 false := ⟨891,by decide⟩
private def p909 : Dom 2 0 false := ⟨909,by decide⟩
private def p913 : Dom 2 0 false := ⟨913,by decide⟩
private def p915 : Dom 2 0 false := ⟨915,by decide⟩
private def p918 : Dom 2 0 false := ⟨918,by decide⟩
private def p926 : Dom 2 0 false := ⟨926,by decide⟩
private def p927 : Dom 2 0 false := ⟨927,by decide⟩
private def p938 : Dom 2 0 false := ⟨938,by decide⟩
private def p946 : Dom 2 0 false := ⟨946,by decide⟩
private def p981 : Dom 2 0 false := ⟨981,by decide⟩
private def p984 : Dom 2 0 false := ⟨984,by decide⟩
private def p985 : Dom 2 0 false := ⟨985,by decide⟩
private def p1012 : Dom 2 0 false := ⟨1012,by decide⟩
private def blocks : List (Block (Dom 2 0 false)) := [
  [(p529,p696),(p804,p909)],
  [(p239,p244),(p650,p657)],
  [(p221,p449),(p516,p792)],
  [(p337,p452),(p774,p915)],
  [(p10,p387),(p543,p918)],
  [(p644,p743),(p771,p864)],
  [(p72,p77),(p666,p671)],
  [(p266,p340),(p394,p468)],
  [(p93,p418),(p554,p981)],
  [(p186,p263),(p585,p1012)],
  [(p168,p273),(p740,p861)],
  [(p522,p568),(p717,p767)],
  [(p176,p329),(p642,p891)],
  [(p269,p496),(p544,p733)],
  [(p28,p442),(p652,p810)],
  [(p536,p589),(p641,p724)],
  [(p518,p667),(p770,p927)],
  [(p15,p216),(p841,p926)],
  [(p515,p639),(p647,p763)],
  [(p21,p190),(p275,p440)],
  [(p111,p200),(p517,p674)],
  [(p294,p461),(p818,p985)],
  [(p5,p356),(p518,p871)],
  [(p69,p314),(p717,p946)],
  [(p379,p487),(p836,p984)],
  [(p19,p46),(p669,p672)],
  [(p13,p397),(p529,p913)],
  [(p50,p422),(p574,p938)]]
theorem hard : HardOne (@project 2 0 false) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B200_5
namespace B200_24
private def p1 : Dom 2 0 false := ⟨1,by decide⟩
private def p4 : Dom 2 0 false := ⟨4,by decide⟩
private def p20 : Dom 2 0 false := ⟨20,by decide⟩
private def p27 : Dom 2 0 false := ⟨27,by decide⟩
private def p58 : Dom 2 0 false := ⟨58,by decide⟩
private def p72 : Dom 2 0 false := ⟨72,by decide⟩
private def p93 : Dom 2 0 false := ⟨93,by decide⟩
private def p100 : Dom 2 0 false := ⟨100,by decide⟩
private def p103 : Dom 2 0 false := ⟨103,by decide⟩
private def p112 : Dom 2 0 false := ⟨112,by decide⟩
private def p130 : Dom 2 0 false := ⟨130,by decide⟩
private def p131 : Dom 2 0 false := ⟨131,by decide⟩
private def p137 : Dom 2 0 false := ⟨137,by decide⟩
private def p140 : Dom 2 0 false := ⟨140,by decide⟩
private def p144 : Dom 2 0 false := ⟨144,by decide⟩
private def p156 : Dom 2 0 false := ⟨156,by decide⟩
private def p170 : Dom 2 0 false := ⟨170,by decide⟩
private def p174 : Dom 2 0 false := ⟨174,by decide⟩
private def p184 : Dom 2 0 false := ⟨184,by decide⟩
private def p190 : Dom 2 0 false := ⟨190,by decide⟩
private def p216 : Dom 2 0 false := ⟨216,by decide⟩
private def p220 : Dom 2 0 false := ⟨220,by decide⟩
private def p232 : Dom 2 0 false := ⟨232,by decide⟩
private def p239 : Dom 2 0 false := ⟨239,by decide⟩
private def p244 : Dom 2 0 false := ⟨244,by decide⟩
private def p255 : Dom 2 0 false := ⟨255,by decide⟩
private def p261 : Dom 2 0 false := ⟨261,by decide⟩
private def p266 : Dom 2 0 false := ⟨266,by decide⟩
private def p274 : Dom 2 0 false := ⟨274,by decide⟩
private def p275 : Dom 2 0 false := ⟨275,by decide⟩
private def p277 : Dom 2 0 false := ⟨277,by decide⟩
private def p281 : Dom 2 0 false := ⟨281,by decide⟩
private def p290 : Dom 2 0 false := ⟨290,by decide⟩
private def p294 : Dom 2 0 false := ⟨294,by decide⟩
private def p316 : Dom 2 0 false := ⟨316,by decide⟩
private def p320 : Dom 2 0 false := ⟨320,by decide⟩
private def p332 : Dom 2 0 false := ⟨332,by decide⟩
private def p333 : Dom 2 0 false := ⟨333,by decide⟩
private def p336 : Dom 2 0 false := ⟨336,by decide⟩
private def p340 : Dom 2 0 false := ⟨340,by decide⟩
private def p368 : Dom 2 0 false := ⟨368,by decide⟩
private def p372 : Dom 2 0 false := ⟨372,by decide⟩
private def p379 : Dom 2 0 false := ⟨379,by decide⟩
private def p380 : Dom 2 0 false := ⟨380,by decide⟩
private def p384 : Dom 2 0 false := ⟨384,by decide⟩
private def p386 : Dom 2 0 false := ⟨386,by decide⟩
private def p387 : Dom 2 0 false := ⟨387,by decide⟩
private def p410 : Dom 2 0 false := ⟨410,by decide⟩
private def p415 : Dom 2 0 false := ⟨415,by decide⟩
private def p424 : Dom 2 0 false := ⟨424,by decide⟩
private def p452 : Dom 2 0 false := ⟨452,by decide⟩
private def p457 : Dom 2 0 false := ⟨457,by decide⟩
private def p460 : Dom 2 0 false := ⟨460,by decide⟩
private def p477 : Dom 2 0 false := ⟨477,by decide⟩
private def p484 : Dom 2 0 false := ⟨484,by decide⟩
private def p500 : Dom 2 0 false := ⟨500,by decide⟩
private def p504 : Dom 2 0 false := ⟨504,by decide⟩
private def p507 : Dom 2 0 false := ⟨507,by decide⟩
private def p514 : Dom 2 0 false := ⟨514,by decide⟩
private def p520 : Dom 2 0 false := ⟨520,by decide⟩
private def p521 : Dom 2 0 false := ⟨521,by decide⟩
private def p529 : Dom 2 0 false := ⟨529,by decide⟩
private def p530 : Dom 2 0 false := ⟨530,by decide⟩
private def p531 : Dom 2 0 false := ⟨531,by decide⟩
private def p533 : Dom 2 0 false := ⟨533,by decide⟩
private def p541 : Dom 2 0 false := ⟨541,by decide⟩
private def p564 : Dom 2 0 false := ⟨564,by decide⟩
private def p577 : Dom 2 0 false := ⟨577,by decide⟩
private def p600 : Dom 2 0 false := ⟨600,by decide⟩
private def p608 : Dom 2 0 false := ⟨608,by decide⟩
private def p619 : Dom 2 0 false := ⟨619,by decide⟩
private def p623 : Dom 2 0 false := ⟨623,by decide⟩
private def p640 : Dom 2 0 false := ⟨640,by decide⟩
private def p641 : Dom 2 0 false := ⟨641,by decide⟩
private def p644 : Dom 2 0 false := ⟨644,by decide⟩
private def p651 : Dom 2 0 false := ⟨651,by decide⟩
private def p652 : Dom 2 0 false := ⟨652,by decide⟩
private def p667 : Dom 2 0 false := ⟨667,by decide⟩
private def p669 : Dom 2 0 false := ⟨669,by decide⟩
private def p700 : Dom 2 0 false := ⟨700,by decide⟩
private def p720 : Dom 2 0 false := ⟨720,by decide⟩
private def p739 : Dom 2 0 false := ⟨739,by decide⟩
private def p740 : Dom 2 0 false := ⟨740,by decide⟩
private def p768 : Dom 2 0 false := ⟨768,by decide⟩
private def p779 : Dom 2 0 false := ⟨779,by decide⟩
private def p790 : Dom 2 0 false := ⟨790,by decide⟩
private def p798 : Dom 2 0 false := ⟨798,by decide⟩
private def p799 : Dom 2 0 false := ⟨799,by decide⟩
private def p802 : Dom 2 0 false := ⟨802,by decide⟩
private def p810 : Dom 2 0 false := ⟨810,by decide⟩
private def p814 : Dom 2 0 false := ⟨814,by decide⟩
private def p833 : Dom 2 0 false := ⟨833,by decide⟩
private def p845 : Dom 2 0 false := ⟨845,by decide⟩
private def p860 : Dom 2 0 false := ⟨860,by decide⟩
private def p867 : Dom 2 0 false := ⟨867,by decide⟩
private def p911 : Dom 2 0 false := ⟨911,by decide⟩
private def p918 : Dom 2 0 false := ⟨918,by decide⟩
private def p919 : Dom 2 0 false := ⟨919,by decide⟩
private def p923 : Dom 2 0 false := ⟨923,by decide⟩
private def p924 : Dom 2 0 false := ⟨924,by decide⟩
private def p958 : Dom 2 0 false := ⟨958,by decide⟩
private def p980 : Dom 2 0 false := ⟨980,by decide⟩
private def p1011 : Dom 2 0 false := ⟨1011,by decide⟩
private def p1012 : Dom 2 0 false := ⟨1012,by decide⟩
private def blocks : List (Block (Dom 2 0 false)) := [
  [(p619,p640),(p799,p1012)],
  [(p333,p504),(p802,p919)],
  [(p140,p336),(p520,p980)],
  [(p103,p239),(p798,p918)],
  [(p4,p137),(p274,p415)],
  [(p372,p379),(p608,p623)],
  [(p380,p424),(p600,p652)],
  [(p144,p220),(p316,p368)],
  [(p156,p500),(p564,p860)],
  [(p277,p290),(p651,p700)],
  [(p20,p93),(p384,p457)],
  [(p72,p460),(p644,p768)],
  [(p244,p484),(p739,p1011)],
  [(p27,p130),(p514,p667)],
  [(p58,p100),(p410,p452)],
  [(p174,p281),(p521,p958)],
  [(p275,p387),(p779,p923)],
  [(p266,p386),(p533,p669)],
  [(p1,p281),(p644,p924)],
  [(p184,p410),(p577,p867)],
  [(p255,p507),(p530,p790)],
  [(p320,p332),(p529,p541)],
  [(p112,p190),(p833,p911)],
  [(p232,p294),(p740,p810)],
  [(p170,p261),(p641,p814)],
  [(p131,p477),(p531,p845)],
  [(p216,p340),(p720,p860)]]
theorem hard : HardOne (@project 2 0 false) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B200_24
end C03FiveFormal
