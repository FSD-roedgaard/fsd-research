import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B310_9
private def p0 : Dom 3 1 false := ⟨0,by decide⟩
private def p4 : Dom 3 1 false := ⟨4,by decide⟩
private def p17 : Dom 3 1 false := ⟨17,by decide⟩
private def p22 : Dom 3 1 false := ⟨22,by decide⟩
private def p59 : Dom 3 1 false := ⟨59,by decide⟩
private def p68 : Dom 3 1 false := ⟨68,by decide⟩
private def p78 : Dom 3 1 false := ⟨78,by decide⟩
private def p79 : Dom 3 1 false := ⟨79,by decide⟩
private def p96 : Dom 3 1 false := ⟨96,by decide⟩
private def p100 : Dom 3 1 false := ⟨100,by decide⟩
private def p103 : Dom 3 1 false := ⟨103,by decide⟩
private def p115 : Dom 3 1 false := ⟨115,by decide⟩
private def p121 : Dom 3 1 false := ⟨121,by decide⟩
private def p122 : Dom 3 1 false := ⟨122,by decide⟩
private def p125 : Dom 3 1 false := ⟨125,by decide⟩
private def p162 : Dom 3 1 false := ⟨162,by decide⟩
private def p165 : Dom 3 1 false := ⟨165,by decide⟩
private def p167 : Dom 3 1 false := ⟨167,by decide⟩
private def p174 : Dom 3 1 false := ⟨174,by decide⟩
private def p185 : Dom 3 1 false := ⟨185,by decide⟩
private def p190 : Dom 3 1 false := ⟨190,by decide⟩
private def p199 : Dom 3 1 false := ⟨199,by decide⟩
private def p202 : Dom 3 1 false := ⟨202,by decide⟩
private def p203 : Dom 3 1 false := ⟨203,by decide⟩
private def p204 : Dom 3 1 false := ⟨204,by decide⟩
private def p208 : Dom 3 1 false := ⟨208,by decide⟩
private def p215 : Dom 3 1 false := ⟨215,by decide⟩
private def p239 : Dom 3 1 false := ⟨239,by decide⟩
private def p257 : Dom 3 1 false := ⟨257,by decide⟩
private def p259 : Dom 3 1 false := ⟨259,by decide⟩
private def p260 : Dom 3 1 false := ⟨260,by decide⟩
private def p261 : Dom 3 1 false := ⟨261,by decide⟩
private def p272 : Dom 3 1 false := ⟨272,by decide⟩
private def p278 : Dom 3 1 false := ⟨278,by decide⟩
private def p294 : Dom 3 1 false := ⟨294,by decide⟩
private def p350 : Dom 3 1 false := ⟨350,by decide⟩
private def p355 : Dom 3 1 false := ⟨355,by decide⟩
private def p368 : Dom 3 1 false := ⟨368,by decide⟩
private def p378 : Dom 3 1 false := ⟨378,by decide⟩
private def p381 : Dom 3 1 false := ⟨381,by decide⟩
private def p399 : Dom 3 1 false := ⟨399,by decide⟩
private def p423 : Dom 3 1 false := ⟨423,by decide⟩
private def p425 : Dom 3 1 false := ⟨425,by decide⟩
private def p430 : Dom 3 1 false := ⟨430,by decide⟩
private def p441 : Dom 3 1 false := ⟨441,by decide⟩
private def p446 : Dom 3 1 false := ⟨446,by decide⟩
private def p455 : Dom 3 1 false := ⟨455,by decide⟩
private def p458 : Dom 3 1 false := ⟨458,by decide⟩
private def p459 : Dom 3 1 false := ⟨459,by decide⟩
private def p474 : Dom 3 1 false := ⟨474,by decide⟩
private def p477 : Dom 3 1 false := ⟨477,by decide⟩
private def p515 : Dom 3 1 false := ⟨515,by decide⟩
private def p516 : Dom 3 1 false := ⟨516,by decide⟩
private def p517 : Dom 3 1 false := ⟨517,by decide⟩
private def p530 : Dom 3 1 false := ⟨530,by decide⟩
private def p532 : Dom 3 1 false := ⟨532,by decide⟩
private def p553 : Dom 3 1 false := ⟨553,by decide⟩
private def p555 : Dom 3 1 false := ⟨555,by decide⟩
private def p566 : Dom 3 1 false := ⟨566,by decide⟩
private def p580 : Dom 3 1 false := ⟨580,by decide⟩
private def p596 : Dom 3 1 false := ⟨596,by decide⟩
private def p608 : Dom 3 1 false := ⟨608,by decide⟩
private def p624 : Dom 3 1 false := ⟨624,by decide⟩
private def p627 : Dom 3 1 false := ⟨627,by decide⟩
private def p631 : Dom 3 1 false := ⟨631,by decide⟩
private def p653 : Dom 3 1 false := ⟨653,by decide⟩
private def p668 : Dom 3 1 false := ⟨668,by decide⟩
private def p681 : Dom 3 1 false := ⟨681,by decide⟩
private def p683 : Dom 3 1 false := ⟨683,by decide⟩
private def p686 : Dom 3 1 false := ⟨686,by decide⟩
private def p697 : Dom 3 1 false := ⟨697,by decide⟩
private def p714 : Dom 3 1 false := ⟨714,by decide⟩
private def p715 : Dom 3 1 false := ⟨715,by decide⟩
private def p720 : Dom 3 1 false := ⟨720,by decide⟩
private def p741 : Dom 3 1 false := ⟨741,by decide⟩
private def p770 : Dom 3 1 false := ⟨770,by decide⟩
private def p772 : Dom 3 1 false := ⟨772,by decide⟩
private def p788 : Dom 3 1 false := ⟨788,by decide⟩
private def p790 : Dom 3 1 false := ⟨790,by decide⟩
private def p815 : Dom 3 1 false := ⟨815,by decide⟩
private def p825 : Dom 3 1 false := ⟨825,by decide⟩
private def p827 : Dom 3 1 false := ⟨827,by decide⟩
private def p829 : Dom 3 1 false := ⟨829,by decide⟩
private def p833 : Dom 3 1 false := ⟨833,by decide⟩
private def p836 : Dom 3 1 false := ⟨836,by decide⟩
private def p843 : Dom 3 1 false := ⟨843,by decide⟩
private def p847 : Dom 3 1 false := ⟨847,by decide⟩
private def p852 : Dom 3 1 false := ⟨852,by decide⟩
private def p871 : Dom 3 1 false := ⟨871,by decide⟩
private def p877 : Dom 3 1 false := ⟨877,by decide⟩
private def p880 : Dom 3 1 false := ⟨880,by decide⟩
private def p884 : Dom 3 1 false := ⟨884,by decide⟩
private def p887 : Dom 3 1 false := ⟨887,by decide⟩
private def p924 : Dom 3 1 false := ⟨924,by decide⟩
private def p925 : Dom 3 1 false := ⟨925,by decide⟩
private def p926 : Dom 3 1 false := ⟨926,by decide⟩
private def p928 : Dom 3 1 false := ⟨928,by decide⟩
private def p940 : Dom 3 1 false := ⟨940,by decide⟩
private def p942 : Dom 3 1 false := ⟨942,by decide⟩
private def p949 : Dom 3 1 false := ⟨949,by decide⟩
private def p958 : Dom 3 1 false := ⟨958,by decide⟩
private def p983 : Dom 3 1 false := ⟨983,by decide⟩
private def p997 : Dom 3 1 false := ⟨997,by decide⟩
private def p1018 : Dom 3 1 false := ⟨1018,by decide⟩
private def blocks : List (Block (Dom 3 1 false)) := [
  [(p96,p430),(p697,p887)],
  [(p190,p458),(p624,p772)],
  [(p4,p259),(p627,p884)],
  [(p103,p441),(p714,p788)],
  [(p199,p378),(p720,p877)],
  [(p208,p215),(p681,p686)],
  [(p68,p174),(p852,p958)],
  [(p260,p381),(p446,p455)],
  [(p125,p474),(p530,p949)],
  [(p185,p477),(p515,p871)],
  [(p121,p165),(p880,p940)],
  [(p100,p115),(p257,p278)],
  [(p79,p162),(p294,p459)],
  [(p59,p78),(p261,p368)],
  [(p0,p202),(p355,p425)],
  [(p517,p683),(p843,p997)],
  [(p122,p203),(p815,p926)],
  [(p17,p399),(p668,p770)],
  [(p596,p653),(p836,p925)],
  [(p167,p272),(p555,p924)],
  [(p22,p239),(p350,p423)],
  [(p103,p204),(p608,p715)],
  [(p516,p741),(p833,p928)],
  [(p532,p553),(p772,p825)],
  [(p566,p580),(p829,p847)],
  [(p631,p686),(p887,p942)],
  [(p790,p827),(p983,p1018)]]
theorem hard : HardOne (@project 3 1 false) (query 9) := by
  apply check_hard _ _ blocks <;> decide
end B310_9
namespace B310_18
private def p2 : Dom 3 1 false := ⟨2,by decide⟩
private def p16 : Dom 3 1 false := ⟨16,by decide⟩
private def p23 : Dom 3 1 false := ⟨23,by decide⟩
private def p45 : Dom 3 1 false := ⟨45,by decide⟩
private def p48 : Dom 3 1 false := ⟨48,by decide⟩
private def p54 : Dom 3 1 false := ⟨54,by decide⟩
private def p61 : Dom 3 1 false := ⟨61,by decide⟩
private def p63 : Dom 3 1 false := ⟨63,by decide⟩
private def p78 : Dom 3 1 false := ⟨78,by decide⟩
private def p84 : Dom 3 1 false := ⟨84,by decide⟩
private def p95 : Dom 3 1 false := ⟨95,by decide⟩
private def p105 : Dom 3 1 false := ⟨105,by decide⟩
private def p106 : Dom 3 1 false := ⟨106,by decide⟩
private def p112 : Dom 3 1 false := ⟨112,by decide⟩
private def p141 : Dom 3 1 false := ⟨141,by decide⟩
private def p144 : Dom 3 1 false := ⟨144,by decide⟩
private def p146 : Dom 3 1 false := ⟨146,by decide⟩
private def p171 : Dom 3 1 false := ⟨171,by decide⟩
private def p185 : Dom 3 1 false := ⟨185,by decide⟩
private def p192 : Dom 3 1 false := ⟨192,by decide⟩
private def p209 : Dom 3 1 false := ⟨209,by decide⟩
private def p214 : Dom 3 1 false := ⟨214,by decide⟩
private def p221 : Dom 3 1 false := ⟨221,by decide⟩
private def p240 : Dom 3 1 false := ⟨240,by decide⟩
private def p255 : Dom 3 1 false := ⟨255,by decide⟩
private def p274 : Dom 3 1 false := ⟨274,by decide⟩
private def p290 : Dom 3 1 false := ⟨290,by decide⟩
private def p299 : Dom 3 1 false := ⟨299,by decide⟩
private def p303 : Dom 3 1 false := ⟨303,by decide⟩
private def p304 : Dom 3 1 false := ⟨304,by decide⟩
private def p315 : Dom 3 1 false := ⟨315,by decide⟩
private def p319 : Dom 3 1 false := ⟨319,by decide⟩
private def p321 : Dom 3 1 false := ⟨321,by decide⟩
private def p325 : Dom 3 1 false := ⟨325,by decide⟩
private def p335 : Dom 3 1 false := ⟨335,by decide⟩
private def p346 : Dom 3 1 false := ⟨346,by decide⟩
private def p347 : Dom 3 1 false := ⟨347,by decide⟩
private def p372 : Dom 3 1 false := ⟨372,by decide⟩
private def p386 : Dom 3 1 false := ⟨386,by decide⟩
private def p387 : Dom 3 1 false := ⟨387,by decide⟩
private def p402 : Dom 3 1 false := ⟨402,by decide⟩
private def p418 : Dom 3 1 false := ⟨418,by decide⟩
private def p421 : Dom 3 1 false := ⟨421,by decide⟩
private def p437 : Dom 3 1 false := ⟨437,by decide⟩
private def p443 : Dom 3 1 false := ⟨443,by decide⟩
private def p454 : Dom 3 1 false := ⟨454,by decide⟩
private def p455 : Dom 3 1 false := ⟨455,by decide⟩
private def p474 : Dom 3 1 false := ⟨474,by decide⟩
private def p477 : Dom 3 1 false := ⟨477,by decide⟩
private def p490 : Dom 3 1 false := ⟨490,by decide⟩
private def p495 : Dom 3 1 false := ⟨495,by decide⟩
private def p502 : Dom 3 1 false := ⟨502,by decide⟩
private def p516 : Dom 3 1 false := ⟨516,by decide⟩
private def p518 : Dom 3 1 false := ⟨518,by decide⟩
private def p528 : Dom 3 1 false := ⟨528,by decide⟩
private def p550 : Dom 3 1 false := ⟨550,by decide⟩
private def p553 : Dom 3 1 false := ⟨553,by decide⟩
private def p557 : Dom 3 1 false := ⟨557,by decide⟩
private def p566 : Dom 3 1 false := ⟨566,by decide⟩
private def p569 : Dom 3 1 false := ⟨569,by decide⟩
private def p596 : Dom 3 1 false := ⟨596,by decide⟩
private def p617 : Dom 3 1 false := ⟨617,by decide⟩
private def p618 : Dom 3 1 false := ⟨618,by decide⟩
private def p622 : Dom 3 1 false := ⟨622,by decide⟩
private def p624 : Dom 3 1 false := ⟨624,by decide⟩
private def p628 : Dom 3 1 false := ⟨628,by decide⟩
private def p631 : Dom 3 1 false := ⟨631,by decide⟩
private def p634 : Dom 3 1 false := ⟨634,by decide⟩
private def p637 : Dom 3 1 false := ⟨637,by decide⟩
private def p653 : Dom 3 1 false := ⟨653,by decide⟩
private def p655 : Dom 3 1 false := ⟨655,by decide⟩
private def p658 : Dom 3 1 false := ⟨658,by decide⟩
private def p679 : Dom 3 1 false := ⟨679,by decide⟩
private def p715 : Dom 3 1 false := ⟨715,by decide⟩
private def p731 : Dom 3 1 false := ⟨731,by decide⟩
private def p741 : Dom 3 1 false := ⟨741,by decide⟩
private def p748 : Dom 3 1 false := ⟨748,by decide⟩
private def p751 : Dom 3 1 false := ⟨751,by decide⟩
private def p768 : Dom 3 1 false := ⟨768,by decide⟩
private def p772 : Dom 3 1 false := ⟨772,by decide⟩
private def p788 : Dom 3 1 false := ⟨788,by decide⟩
private def p790 : Dom 3 1 false := ⟨790,by decide⟩
private def p816 : Dom 3 1 false := ⟨816,by decide⟩
private def p820 : Dom 3 1 false := ⟨820,by decide⟩
private def p827 : Dom 3 1 false := ⟨827,by decide⟩
private def p833 : Dom 3 1 false := ⟨833,by decide⟩
private def p837 : Dom 3 1 false := ⟨837,by decide⟩
private def p848 : Dom 3 1 false := ⟨848,by decide⟩
private def p858 : Dom 3 1 false := ⟨858,by decide⟩
private def p863 : Dom 3 1 false := ⟨863,by decide⟩
private def p864 : Dom 3 1 false := ⟨864,by decide⟩
private def p877 : Dom 3 1 false := ⟨877,by decide⟩
private def p884 : Dom 3 1 false := ⟨884,by decide⟩
private def p911 : Dom 3 1 false := ⟨911,by decide⟩
private def p924 : Dom 3 1 false := ⟨924,by decide⟩
private def p927 : Dom 3 1 false := ⟨927,by decide⟩
private def p930 : Dom 3 1 false := ⟨930,by decide⟩
private def p933 : Dom 3 1 false := ⟨933,by decide⟩
private def p953 : Dom 3 1 false := ⟨953,by decide⟩
private def p955 : Dom 3 1 false := ⟨955,by decide⟩
private def p956 : Dom 3 1 false := ⟨956,by decide⟩
private def p976 : Dom 3 1 false := ⟨976,by decide⟩
private def p987 : Dom 3 1 false := ⟨987,by decide⟩
private def p988 : Dom 3 1 false := ⟨988,by decide⟩
private def p1001 : Dom 3 1 false := ⟨1001,by decide⟩
private def p1002 : Dom 3 1 false := ⟨1002,by decide⟩
private def p1008 : Dom 3 1 false := ⟨1008,by decide⟩
private def blocks : List (Block (Dom 3 1 false)) := [
  [(p274,p474),(p877,p933)],
  [(p105,p421),(p550,p1002)],
  [(p290,p454),(p617,p653)],
  [(p54,p321),(p566,p833)],
  [(p61,p490),(p622,p953)],
  [(p16,p23),(p987,p988)],
  [(p141,p418),(p618,p837)],
  [(p78,p255),(p596,p741)],
  [(p2,p315),(p557,p788)],
  [(p144,p347),(p624,p955)],
  [(p63,p95),(p816,p848)],
  [(p171,p443),(p528,p768)],
  [(p240,p303),(p637,p930)],
  [(p214,p335),(p655,p790)],
  [(p516,p751),(p884,p927)],
  [(p325,p387),(p858,p924)],
  [(p146,p209),(p437,p502)],
  [(p112,p192),(p864,p976)],
  [(p346,p477),(p827,p956)],
  [(p185,p402),(p628,p863)],
  [(p319,p495),(p631,p679)],
  [(p45,p304),(p553,p820)],
  [(p84,p455),(p634,p1001)],
  [(p106,p386),(p748,p772)],
  [(p48,p372),(p715,p911)],
  [(p221,p299),(p518,p1008)],
  [(p569,p624),(p658,p731)]]
theorem hard : HardOne (@project 3 1 false) (query 18) := by
  apply check_hard _ _ blocks <;> decide
end B310_18
end C03FiveFormal
