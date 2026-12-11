import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B410_3
private def p10 : Dom 4 1 false := ⟨10,by decide⟩
private def p11 : Dom 4 1 false := ⟨11,by decide⟩
private def p12 : Dom 4 1 false := ⟨12,by decide⟩
private def p55 : Dom 4 1 false := ⟨55,by decide⟩
private def p64 : Dom 4 1 false := ⟨64,by decide⟩
private def p68 : Dom 4 1 false := ⟨68,by decide⟩
private def p69 : Dom 4 1 false := ⟨69,by decide⟩
private def p82 : Dom 4 1 false := ⟨82,by decide⟩
private def p83 : Dom 4 1 false := ⟨83,by decide⟩
private def p95 : Dom 4 1 false := ⟨95,by decide⟩
private def p104 : Dom 4 1 false := ⟨104,by decide⟩
private def p125 : Dom 4 1 false := ⟨125,by decide⟩
private def p126 : Dom 4 1 false := ⟨126,by decide⟩
private def p128 : Dom 4 1 false := ⟨128,by decide⟩
private def p137 : Dom 4 1 false := ⟨137,by decide⟩
private def p165 : Dom 4 1 false := ⟨165,by decide⟩
private def p173 : Dom 4 1 false := ⟨173,by decide⟩
private def p177 : Dom 4 1 false := ⟨177,by decide⟩
private def p182 : Dom 4 1 false := ⟨182,by decide⟩
private def p187 : Dom 4 1 false := ⟨187,by decide⟩
private def p188 : Dom 4 1 false := ⟨188,by decide⟩
private def p193 : Dom 4 1 false := ⟨193,by decide⟩
private def p211 : Dom 4 1 false := ⟨211,by decide⟩
private def p221 : Dom 4 1 false := ⟨221,by decide⟩
private def p241 : Dom 4 1 false := ⟨241,by decide⟩
private def p247 : Dom 4 1 false := ⟨247,by decide⟩
private def p252 : Dom 4 1 false := ⟨252,by decide⟩
private def p258 : Dom 4 1 false := ⟨258,by decide⟩
private def p259 : Dom 4 1 false := ⟨259,by decide⟩
private def p262 : Dom 4 1 false := ⟨262,by decide⟩
private def p286 : Dom 4 1 false := ⟨286,by decide⟩
private def p288 : Dom 4 1 false := ⟨288,by decide⟩
private def p292 : Dom 4 1 false := ⟨292,by decide⟩
private def p294 : Dom 4 1 false := ⟨294,by decide⟩
private def p297 : Dom 4 1 false := ⟨297,by decide⟩
private def p299 : Dom 4 1 false := ⟨299,by decide⟩
private def p303 : Dom 4 1 false := ⟨303,by decide⟩
private def p314 : Dom 4 1 false := ⟨314,by decide⟩
private def p324 : Dom 4 1 false := ⟨324,by decide⟩
private def p352 : Dom 4 1 false := ⟨352,by decide⟩
private def p359 : Dom 4 1 false := ⟨359,by decide⟩
private def p365 : Dom 4 1 false := ⟨365,by decide⟩
private def p399 : Dom 4 1 false := ⟨399,by decide⟩
private def p408 : Dom 4 1 false := ⟨408,by decide⟩
private def p410 : Dom 4 1 false := ⟨410,by decide⟩
private def p411 : Dom 4 1 false := ⟨411,by decide⟩
private def p418 : Dom 4 1 false := ⟨418,by decide⟩
private def p423 : Dom 4 1 false := ⟨423,by decide⟩
private def p425 : Dom 4 1 false := ⟨425,by decide⟩
private def p430 : Dom 4 1 false := ⟨430,by decide⟩
private def p436 : Dom 4 1 false := ⟨436,by decide⟩
private def p445 : Dom 4 1 false := ⟨445,by decide⟩
private def p449 : Dom 4 1 false := ⟨449,by decide⟩
private def p458 : Dom 4 1 false := ⟨458,by decide⟩
private def p460 : Dom 4 1 false := ⟨460,by decide⟩
private def p466 : Dom 4 1 false := ⟨466,by decide⟩
private def p473 : Dom 4 1 false := ⟨473,by decide⟩
private def p479 : Dom 4 1 false := ⟨479,by decide⟩
private def p489 : Dom 4 1 false := ⟨489,by decide⟩
private def p504 : Dom 4 1 false := ⟨504,by decide⟩
private def p558 : Dom 4 1 false := ⟨558,by decide⟩
private def p567 : Dom 4 1 false := ⟨567,by decide⟩
private def p584 : Dom 4 1 false := ⟨584,by decide⟩
private def p588 : Dom 4 1 false := ⟨588,by decide⟩
private def p589 : Dom 4 1 false := ⟨589,by decide⟩
private def p594 : Dom 4 1 false := ⟨594,by decide⟩
private def p598 : Dom 4 1 false := ⟨598,by decide⟩
private def p611 : Dom 4 1 false := ⟨611,by decide⟩
private def p640 : Dom 4 1 false := ⟨640,by decide⟩
private def p648 : Dom 4 1 false := ⟨648,by decide⟩
private def p662 : Dom 4 1 false := ⟨662,by decide⟩
private def p669 : Dom 4 1 false := ⟨669,by decide⟩
private def p670 : Dom 4 1 false := ⟨670,by decide⟩
private def p687 : Dom 4 1 false := ⟨687,by decide⟩
private def p697 : Dom 4 1 false := ⟨697,by decide⟩
private def p719 : Dom 4 1 false := ⟨719,by decide⟩
private def p724 : Dom 4 1 false := ⟨724,by decide⟩
private def p739 : Dom 4 1 false := ⟨739,by decide⟩
private def p741 : Dom 4 1 false := ⟨741,by decide⟩
private def p767 : Dom 4 1 false := ⟨767,by decide⟩
private def p768 : Dom 4 1 false := ⟨768,by decide⟩
private def p771 : Dom 4 1 false := ⟨771,by decide⟩
private def p793 : Dom 4 1 false := ⟨793,by decide⟩
private def p794 : Dom 4 1 false := ⟨794,by decide⟩
private def p797 : Dom 4 1 false := ⟨797,by decide⟩
private def p806 : Dom 4 1 false := ⟨806,by decide⟩
private def p813 : Dom 4 1 false := ⟨813,by decide⟩
private def p837 : Dom 4 1 false := ⟨837,by decide⟩
private def p842 : Dom 4 1 false := ⟨842,by decide⟩
private def p850 : Dom 4 1 false := ⟨850,by decide⟩
private def p864 : Dom 4 1 false := ⟨864,by decide⟩
private def p878 : Dom 4 1 false := ⟨878,by decide⟩
private def p888 : Dom 4 1 false := ⟨888,by decide⟩
private def p899 : Dom 4 1 false := ⟨899,by decide⟩
private def p909 : Dom 4 1 false := ⟨909,by decide⟩
private def p923 : Dom 4 1 false := ⟨923,by decide⟩
private def p942 : Dom 4 1 false := ⟨942,by decide⟩
private def p959 : Dom 4 1 false := ⟨959,by decide⟩
private def p985 : Dom 4 1 false := ⟨985,by decide⟩
private def p990 : Dom 4 1 false := ⟨990,by decide⟩
private def p995 : Dom 4 1 false := ⟨995,by decide⟩
private def p1007 : Dom 4 1 false := ⟨1007,by decide⟩
private def p1019 : Dom 4 1 false := ⟨1019,by decide⟩
private def p1021 : Dom 4 1 false := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 4 1 false)) := [
  [(p558,p687),(p794,p923)],
  [(p69,p83),(p418,p436)],
  [(p188,p460),(p598,p806)],
  [(p221,p359),(p697,p771)],
  [(p211,p314),(p567,p990)],
  [(p95,p262),(p724,p909)],
  [(p125,p258),(p594,p813)],
  [(p288,p324),(p430,p458)],
  [(p165,p489),(p719,p899)],
  [(p11,p55),(p850,p878)],
  [(p177,p292),(p648,p797)],
  [(p68,p408),(p662,p842)],
  [(p128,p286),(p611,p1021)],
  [(p82,p252),(p768,p942)],
  [(p241,p399),(p669,p995)],
  [(p449,p479),(p640,p670)],
  [(p297,p303),(p739,p741)],
  [(p12,p187),(p584,p767)],
  [(p104,p410),(p589,p959)],
  [(p173,p504),(p588,p793)],
  [(p10,p125),(p182,p193)],
  [(p55,p126),(p411,p466)],
  [(p259,p445),(p837,p1019)],
  [(p137,p247),(p423,p473)],
  [(p294,p425),(p864,p1007)],
  [(p11,p64),(p299,p352)],
  [(p365,p460),(p888,p985)]]
theorem hard : HardOne (@project 4 1 false) (query 3) := by
  apply check_hard _ _ blocks <;> decide
end B410_3
namespace B410_21
private def p2 : Dom 4 1 false := ⟨2,by decide⟩
private def p3 : Dom 4 1 false := ⟨3,by decide⟩
private def p5 : Dom 4 1 false := ⟨5,by decide⟩
private def p10 : Dom 4 1 false := ⟨10,by decide⟩
private def p51 : Dom 4 1 false := ⟨51,by decide⟩
private def p53 : Dom 4 1 false := ⟨53,by decide⟩
private def p59 : Dom 4 1 false := ⟨59,by decide⟩
private def p76 : Dom 4 1 false := ⟨76,by decide⟩
private def p91 : Dom 4 1 false := ⟨91,by decide⟩
private def p122 : Dom 4 1 false := ⟨122,by decide⟩
private def p126 : Dom 4 1 false := ⟨126,by decide⟩
private def p131 : Dom 4 1 false := ⟨131,by decide⟩
private def p158 : Dom 4 1 false := ⟨158,by decide⟩
private def p168 : Dom 4 1 false := ⟨168,by decide⟩
private def p170 : Dom 4 1 false := ⟨170,by decide⟩
private def p179 : Dom 4 1 false := ⟨179,by decide⟩
private def p192 : Dom 4 1 false := ⟨192,by decide⟩
private def p193 : Dom 4 1 false := ⟨193,by decide⟩
private def p207 : Dom 4 1 false := ⟨207,by decide⟩
private def p212 : Dom 4 1 false := ⟨212,by decide⟩
private def p218 : Dom 4 1 false := ⟨218,by decide⟩
private def p227 : Dom 4 1 false := ⟨227,by decide⟩
private def p235 : Dom 4 1 false := ⟨235,by decide⟩
private def p244 : Dom 4 1 false := ⟨244,by decide⟩
private def p256 : Dom 4 1 false := ⟨256,by decide⟩
private def p257 : Dom 4 1 false := ⟨257,by decide⟩
private def p281 : Dom 4 1 false := ⟨281,by decide⟩
private def p285 : Dom 4 1 false := ⟨285,by decide⟩
private def p303 : Dom 4 1 false := ⟨303,by decide⟩
private def p311 : Dom 4 1 false := ⟨311,by decide⟩
private def p343 : Dom 4 1 false := ⟨343,by decide⟩
private def p344 : Dom 4 1 false := ⟨344,by decide⟩
private def p365 : Dom 4 1 false := ⟨365,by decide⟩
private def p396 : Dom 4 1 false := ⟨396,by decide⟩
private def p407 : Dom 4 1 false := ⟨407,by decide⟩
private def p411 : Dom 4 1 false := ⟨411,by decide⟩
private def p418 : Dom 4 1 false := ⟨418,by decide⟩
private def p423 : Dom 4 1 false := ⟨423,by decide⟩
private def p425 : Dom 4 1 false := ⟨425,by decide⟩
private def p447 : Dom 4 1 false := ⟨447,by decide⟩
private def p449 : Dom 4 1 false := ⟨449,by decide⟩
private def p458 : Dom 4 1 false := ⟨458,by decide⟩
private def p459 : Dom 4 1 false := ⟨459,by decide⟩
private def p467 : Dom 4 1 false := ⟨467,by decide⟩
private def p473 : Dom 4 1 false := ⟨473,by decide⟩
private def p480 : Dom 4 1 false := ⟨480,by decide⟩
private def p498 : Dom 4 1 false := ⟨498,by decide⟩
private def p509 : Dom 4 1 false := ⟨509,by decide⟩
private def p521 : Dom 4 1 false := ⟨521,by decide⟩
private def p523 : Dom 4 1 false := ⟨523,by decide⟩
private def p524 : Dom 4 1 false := ⟨524,by decide⟩
private def p525 : Dom 4 1 false := ⟨525,by decide⟩
private def p561 : Dom 4 1 false := ⟨561,by decide⟩
private def p565 : Dom 4 1 false := ⟨565,by decide⟩
private def p571 : Dom 4 1 false := ⟨571,by decide⟩
private def p584 : Dom 4 1 false := ⟨584,by decide⟩
private def p594 : Dom 4 1 false := ⟨594,by decide⟩
private def p598 : Dom 4 1 false := ⟨598,by decide⟩
private def p612 : Dom 4 1 false := ⟨612,by decide⟩
private def p616 : Dom 4 1 false := ⟨616,by decide⟩
private def p629 : Dom 4 1 false := ⟨629,by decide⟩
private def p640 : Dom 4 1 false := ⟨640,by decide⟩
private def p663 : Dom 4 1 false := ⟨663,by decide⟩
private def p677 : Dom 4 1 false := ⟨677,by decide⟩
private def p682 : Dom 4 1 false := ⟨682,by decide⟩
private def p689 : Dom 4 1 false := ⟨689,by decide⟩
private def p697 : Dom 4 1 false := ⟨697,by decide⟩
private def p700 : Dom 4 1 false := ⟨700,by decide⟩
private def p712 : Dom 4 1 false := ⟨712,by decide⟩
private def p713 : Dom 4 1 false := ⟨713,by decide⟩
private def p722 : Dom 4 1 false := ⟨722,by decide⟩
private def p724 : Dom 4 1 false := ⟨724,by decide⟩
private def p725 : Dom 4 1 false := ⟨725,by decide⟩
private def p732 : Dom 4 1 false := ⟨732,by decide⟩
private def p741 : Dom 4 1 false := ⟨741,by decide⟩
private def p753 : Dom 4 1 false := ⟨753,by decide⟩
private def p754 : Dom 4 1 false := ⟨754,by decide⟩
private def p759 : Dom 4 1 false := ⟨759,by decide⟩
private def p761 : Dom 4 1 false := ⟨761,by decide⟩
private def p762 : Dom 4 1 false := ⟨762,by decide⟩
private def p767 : Dom 4 1 false := ⟨767,by decide⟩
private def p794 : Dom 4 1 false := ⟨794,by decide⟩
private def p795 : Dom 4 1 false := ⟨795,by decide⟩
private def p799 : Dom 4 1 false := ⟨799,by decide⟩
private def p809 : Dom 4 1 false := ⟨809,by decide⟩
private def p811 : Dom 4 1 false := ⟨811,by decide⟩
private def p817 : Dom 4 1 false := ⟨817,by decide⟩
private def p846 : Dom 4 1 false := ⟨846,by decide⟩
private def p878 : Dom 4 1 false := ⟨878,by decide⟩
private def p881 : Dom 4 1 false := ⟨881,by decide⟩
private def p895 : Dom 4 1 false := ⟨895,by decide⟩
private def p897 : Dom 4 1 false := ⟨897,by decide⟩
private def p899 : Dom 4 1 false := ⟨899,by decide⟩
private def p921 : Dom 4 1 false := ⟨921,by decide⟩
private def p939 : Dom 4 1 false := ⟨939,by decide⟩
private def p947 : Dom 4 1 false := ⟨947,by decide⟩
private def p970 : Dom 4 1 false := ⟨970,by decide⟩
private def p973 : Dom 4 1 false := ⟨973,by decide⟩
private def p991 : Dom 4 1 false := ⟨991,by decide⟩
private def p1001 : Dom 4 1 false := ⟨1001,by decide⟩
private def p1004 : Dom 4 1 false := ⟨1004,by decide⟩
private def p1010 : Dom 4 1 false := ⟨1010,by decide⟩
private def p1012 : Dom 4 1 false := ⟨1012,by decide⟩
private def blocks : List (Block (Dom 4 1 false)) := [
  [(p235,p244),(p741,p762)],
  [(p467,p509),(p799,p817)],
  [(p697,p724),(p897,p1004)],
  [(p51,p91),(p168,p192)],
  [(p76,p311),(p565,p846)],
  [(p131,p447),(p725,p1001)],
  [(p525,p594),(p663,p712)],
  [(p122,p158),(p612,p640)],
  [(p459,p498),(p973,p1012)],
  [(p59,p193),(p344,p418)],
  [(p524,p732),(p794,p970)],
  [(p523,p584),(p700,p767)],
  [(p5,p207),(p571,p753)],
  [(p126,p411),(p598,p947)],
  [(p10,p365),(p521,p878)],
  [(p218,p281),(p561,p1010)],
  [(p759,p761),(p881,p895)],
  [(p2,p227),(p257,p480)],
  [(p170,p396),(p677,p899)],
  [(p425,p458),(p682,p713)],
  [(p256,p423),(p629,p722)],
  [(p343,p449),(p612,p754)],
  [(p285,p473),(p795,p991)],
  [(p53,p303),(p689,p939)],
  [(p212,p407),(p616,p811)],
  [(p3,p179),(p809,p921)]]
theorem hard : HardOne (@project 4 1 false) (query 21) := by
  apply check_hard _ _ blocks <;> decide
end B410_21
end C03FiveFormal
