import Blocks
namespace C03FiveFormal
open C01 C03DomainHelper C03Blocks
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace B201_5
private def p33 : Dom 2 0 true := ⟨33,by decide⟩
private def p35 : Dom 2 0 true := ⟨35,by decide⟩
private def p37 : Dom 2 0 true := ⟨37,by decide⟩
private def p39 : Dom 2 0 true := ⟨39,by decide⟩
private def p41 : Dom 2 0 true := ⟨41,by decide⟩
private def p43 : Dom 2 0 true := ⟨43,by decide⟩
private def p47 : Dom 2 0 true := ⟨47,by decide⟩
private def p63 : Dom 2 0 true := ⟨63,by decide⟩
private def p66 : Dom 2 0 true := ⟨66,by decide⟩
private def p67 : Dom 2 0 true := ⟨67,by decide⟩
private def p70 : Dom 2 0 true := ⟨70,by decide⟩
private def p71 : Dom 2 0 true := ⟨71,by decide⟩
private def p74 : Dom 2 0 true := ⟨74,by decide⟩
private def p78 : Dom 2 0 true := ⟨78,by decide⟩
private def p82 : Dom 2 0 true := ⟨82,by decide⟩
private def p91 : Dom 2 0 true := ⟨91,by decide⟩
private def p94 : Dom 2 0 true := ⟨94,by decide⟩
private def p97 : Dom 2 0 true := ⟨97,by decide⟩
private def p98 : Dom 2 0 true := ⟨98,by decide⟩
private def p101 : Dom 2 0 true := ⟨101,by decide⟩
private def p102 : Dom 2 0 true := ⟨102,by decide⟩
private def p110 : Dom 2 0 true := ⟨110,by decide⟩
private def p118 : Dom 2 0 true := ⟨118,by decide⟩
private def p161 : Dom 2 0 true := ⟨161,by decide⟩
private def p163 : Dom 2 0 true := ⟨163,by decide⟩
private def p194 : Dom 2 0 true := ⟨194,by decide⟩
private def p195 : Dom 2 0 true := ⟨195,by decide⟩
private def p210 : Dom 2 0 true := ⟨210,by decide⟩
private def p214 : Dom 2 0 true := ⟨214,by decide⟩
private def p215 : Dom 2 0 true := ⟨215,by decide⟩
private def p219 : Dom 2 0 true := ⟨219,by decide⟩
private def p222 : Dom 2 0 true := ⟨222,by decide⟩
private def p225 : Dom 2 0 true := ⟨225,by decide⟩
private def p226 : Dom 2 0 true := ⟨226,by decide⟩
private def p238 : Dom 2 0 true := ⟨238,by decide⟩
private def p242 : Dom 2 0 true := ⟨242,by decide⟩
private def p253 : Dom 2 0 true := ⟨253,by decide⟩
private def p295 : Dom 2 0 true := ⟨295,by decide⟩
private def p299 : Dom 2 0 true := ⟨299,by decide⟩
private def p307 : Dom 2 0 true := ⟨307,by decide⟩
private def p309 : Dom 2 0 true := ⟨309,by decide⟩
private def p315 : Dom 2 0 true := ⟨315,by decide⟩
private def p327 : Dom 2 0 true := ⟨327,by decide⟩
private def p335 : Dom 2 0 true := ⟨335,by decide⟩
private def p339 : Dom 2 0 true := ⟨339,by decide⟩
private def p342 : Dom 2 0 true := ⟨342,by decide⟩
private def p351 : Dom 2 0 true := ⟨351,by decide⟩
private def p361 : Dom 2 0 true := ⟨361,by decide⟩
private def p362 : Dom 2 0 true := ⟨362,by decide⟩
private def p373 : Dom 2 0 true := ⟨373,by decide⟩
private def p427 : Dom 2 0 true := ⟨427,by decide⟩
private def p439 : Dom 2 0 true := ⟨439,by decide⟩
private def p443 : Dom 2 0 true := ⟨443,by decide⟩
private def p479 : Dom 2 0 true := ⟨479,by decide⟩
private def p486 : Dom 2 0 true := ⟨486,by decide⟩
private def p493 : Dom 2 0 true := ⟨493,by decide⟩
private def p505 : Dom 2 0 true := ⟨505,by decide⟩
private def p506 : Dom 2 0 true := ⟨506,by decide⟩
private def p510 : Dom 2 0 true := ⟨510,by decide⟩
private def p555 : Dom 2 0 true := ⟨555,by decide⟩
private def p559 : Dom 2 0 true := ⟨559,by decide⟩
private def p563 : Dom 2 0 true := ⟨563,by decide⟩
private def p575 : Dom 2 0 true := ⟨575,by decide⟩
private def p578 : Dom 2 0 true := ⟨578,by decide⟩
private def p583 : Dom 2 0 true := ⟨583,by decide⟩
private def p603 : Dom 2 0 true := ⟨603,by decide⟩
private def p621 : Dom 2 0 true := ⟨621,by decide⟩
private def p622 : Dom 2 0 true := ⟨622,by decide⟩
private def p633 : Dom 2 0 true := ⟨633,by decide⟩
private def p634 : Dom 2 0 true := ⟨634,by decide⟩
private def p675 : Dom 2 0 true := ⟨675,by decide⟩
private def p681 : Dom 2 0 true := ⟨681,by decide⟩
private def p691 : Dom 2 0 true := ⟨691,by decide⟩
private def p695 : Dom 2 0 true := ⟨695,by decide⟩
private def p718 : Dom 2 0 true := ⟨718,by decide⟩
private def p722 : Dom 2 0 true := ⟨722,by decide⟩
private def p727 : Dom 2 0 true := ⟨727,by decide⟩
private def p730 : Dom 2 0 true := ⟨730,by decide⟩
private def p746 : Dom 2 0 true := ⟨746,by decide⟩
private def p753 : Dom 2 0 true := ⟨753,by decide⟩
private def p758 : Dom 2 0 true := ⟨758,by decide⟩
private def p762 : Dom 2 0 true := ⟨762,by decide⟩
private def p766 : Dom 2 0 true := ⟨766,by decide⟩
private def p807 : Dom 2 0 true := ⟨807,by decide⟩
private def p811 : Dom 2 0 true := ⟨811,by decide⟩
private def p823 : Dom 2 0 true := ⟨823,by decide⟩
private def p835 : Dom 2 0 true := ⟨835,by decide⟩
private def p839 : Dom 2 0 true := ⟨839,by decide⟩
private def p842 : Dom 2 0 true := ⟨842,by decide⟩
private def p854 : Dom 2 0 true := ⟨854,by decide⟩
private def p874 : Dom 2 0 true := ⟨874,by decide⟩
private def p886 : Dom 2 0 true := ⟨886,by decide⟩
private def p889 : Dom 2 0 true := ⟨889,by decide⟩
private def p890 : Dom 2 0 true := ⟨890,by decide⟩
private def p894 : Dom 2 0 true := ⟨894,by decide⟩
private def p935 : Dom 2 0 true := ⟨935,by decide⟩
private def p939 : Dom 2 0 true := ⟨939,by decide⟩
private def p949 : Dom 2 0 true := ⟨949,by decide⟩
private def p951 : Dom 2 0 true := ⟨951,by decide⟩
private def p955 : Dom 2 0 true := ⟨955,by decide⟩
private def p959 : Dom 2 0 true := ⟨959,by decide⟩
private def p963 : Dom 2 0 true := ⟨963,by decide⟩
private def p966 : Dom 2 0 true := ⟨966,by decide⟩
private def p979 : Dom 2 0 true := ⟨979,by decide⟩
private def p983 : Dom 2 0 true := ⟨983,by decide⟩
private def p991 : Dom 2 0 true := ⟨991,by decide⟩
private def p993 : Dom 2 0 true := ⟨993,by decide⟩
private def p998 : Dom 2 0 true := ⟨998,by decide⟩
private def p1010 : Dom 2 0 true := ⟨1010,by decide⟩
private def p1018 : Dom 2 0 true := ⟨1018,by decide⟩
private def p1021 : Dom 2 0 true := ⟨1021,by decide⟩
private def blocks : List (Block (Dom 2 0 true)) := [
  [(p362,p427),(p886,p951)],
  [(p583,p718),(p842,p963)],
  [(p47,p91),(p675,p727)],
  [(p342,p439),(p563,p722)],
  [(p210,p315),(p559,p966)],
  [(p74,p94),(p939,p959)],
  [(p222,p443),(p578,p807)],
  [(p63,p242),(p874,p935)],
  [(p335,p361),(p479,p505)],
  [(p299,p506),(p823,p998)],
  [(p238,p295),(p691,p890)],
  [(p622,p766),(p835,p979)],
  [(p215,p339),(p575,p955)],
  [(p634,p758),(p894,p1010)],
  [(p327,p362),(p983,p1018)],
  [(p118,p163),(p307,p486)],
  [(p351,p510),(p603,p762)],
  [(p578,p730),(p839,p991)],
  [(p43,p214),(p854,p939)],
  [(p110,p253),(p633,p746)],
  [(p555,p621),(p695,p753)],
  [(p41,p309),(p681,p949)],
  [(p219,p373),(p727,p889)],
  [(p78,p82),(p993,p1021)],
  [(p101,p493),(p675,p811)],
  [(p33,p35),(p66,p67),(p97,p98)],
  [(p37,p39),(p70,p71),(p101,p102)],
  [(p161,p163),(p194,p195),(p225,p226)]]
theorem hard : HardOne (@project 2 0 true) (query 5) := by
  apply check_hard _ _ blocks <;> decide
end B201_5
namespace B201_24
private def p33 : Dom 2 0 true := ⟨33,by decide⟩
private def p49 : Dom 2 0 true := ⟨49,by decide⟩
private def p53 : Dom 2 0 true := ⟨53,by decide⟩
private def p63 : Dom 2 0 true := ⟨63,by decide⟩
private def p66 : Dom 2 0 true := ⟨66,by decide⟩
private def p79 : Dom 2 0 true := ⟨79,by decide⟩
private def p94 : Dom 2 0 true := ⟨94,by decide⟩
private def p98 : Dom 2 0 true := ⟨98,by decide⟩
private def p106 : Dom 2 0 true := ⟨106,by decide⟩
private def p122 : Dom 2 0 true := ⟨122,by decide⟩
private def p161 : Dom 2 0 true := ⟨161,by decide⟩
private def p163 : Dom 2 0 true := ⟨163,by decide⟩
private def p167 : Dom 2 0 true := ⟨167,by decide⟩
private def p171 : Dom 2 0 true := ⟨171,by decide⟩
private def p173 : Dom 2 0 true := ⟨173,by decide⟩
private def p177 : Dom 2 0 true := ⟨177,by decide⟩
private def p179 : Dom 2 0 true := ⟨179,by decide⟩
private def p181 : Dom 2 0 true := ⟨181,by decide⟩
private def p183 : Dom 2 0 true := ⟨183,by decide⟩
private def p189 : Dom 2 0 true := ⟨189,by decide⟩
private def p191 : Dom 2 0 true := ⟨191,by decide⟩
private def p202 : Dom 2 0 true := ⟨202,by decide⟩
private def p210 : Dom 2 0 true := ⟨210,by decide⟩
private def p218 : Dom 2 0 true := ⟨218,by decide⟩
private def p222 : Dom 2 0 true := ⟨222,by decide⟩
private def p289 : Dom 2 0 true := ⟨289,by decide⟩
private def p295 : Dom 2 0 true := ⟨295,by decide⟩
private def p297 : Dom 2 0 true := ⟨297,by decide⟩
private def p299 : Dom 2 0 true := ⟨299,by decide⟩
private def p301 : Dom 2 0 true := ⟨301,by decide⟩
private def p309 : Dom 2 0 true := ⟨309,by decide⟩
private def p315 : Dom 2 0 true := ⟨315,by decide⟩
private def p322 : Dom 2 0 true := ⟨322,by decide⟩
private def p326 : Dom 2 0 true := ⟨326,by decide⟩
private def p346 : Dom 2 0 true := ⟨346,by decide⟩
private def p350 : Dom 2 0 true := ⟨350,by decide⟩
private def p370 : Dom 2 0 true := ⟨370,by decide⟩
private def p377 : Dom 2 0 true := ⟨377,by decide⟩
private def p419 : Dom 2 0 true := ⟨419,by decide⟩
private def p423 : Dom 2 0 true := ⟨423,by decide⟩
private def p425 : Dom 2 0 true := ⟨425,by decide⟩
private def p427 : Dom 2 0 true := ⟨427,by decide⟩
private def p435 : Dom 2 0 true := ⟨435,by decide⟩
private def p441 : Dom 2 0 true := ⟨441,by decide⟩
private def p454 : Dom 2 0 true := ⟨454,by decide⟩
private def p466 : Dom 2 0 true := ⟨466,by decide⟩
private def p470 : Dom 2 0 true := ⟨470,by decide⟩
private def p478 : Dom 2 0 true := ⟨478,by decide⟩
private def p502 : Dom 2 0 true := ⟨502,by decide⟩
private def p506 : Dom 2 0 true := ⟨506,by decide⟩
private def p545 : Dom 2 0 true := ⟨545,by decide⟩
private def p553 : Dom 2 0 true := ⟨553,by decide⟩
private def p555 : Dom 2 0 true := ⟨555,by decide⟩
private def p557 : Dom 2 0 true := ⟨557,by decide⟩
private def p565 : Dom 2 0 true := ⟨565,by decide⟩
private def p567 : Dom 2 0 true := ⟨567,by decide⟩
private def p569 : Dom 2 0 true := ⟨569,by decide⟩
private def p575 : Dom 2 0 true := ⟨575,by decide⟩
private def p602 : Dom 2 0 true := ⟨602,by decide⟩
private def p614 : Dom 2 0 true := ⟨614,by decide⟩
private def p622 : Dom 2 0 true := ⟨622,by decide⟩
private def p638 : Dom 2 0 true := ⟨638,by decide⟩
private def p683 : Dom 2 0 true := ⟨683,by decide⟩
private def p685 : Dom 2 0 true := ⟨685,by decide⟩
private def p691 : Dom 2 0 true := ⟨691,by decide⟩
private def p695 : Dom 2 0 true := ⟨695,by decide⟩
private def p699 : Dom 2 0 true := ⟨699,by decide⟩
private def p710 : Dom 2 0 true := ⟨710,by decide⟩
private def p726 : Dom 2 0 true := ⟨726,by decide⟩
private def p734 : Dom 2 0 true := ⟨734,by decide⟩
private def p765 : Dom 2 0 true := ⟨765,by decide⟩
private def p801 : Dom 2 0 true := ⟨801,by decide⟩
private def p803 : Dom 2 0 true := ⟨803,by decide⟩
private def p821 : Dom 2 0 true := ⟨821,by decide⟩
private def p827 : Dom 2 0 true := ⟨827,by decide⟩
private def p831 : Dom 2 0 true := ⟨831,by decide⟩
private def p838 : Dom 2 0 true := ⟨838,by decide⟩
private def p842 : Dom 2 0 true := ⟨842,by decide⟩
private def p935 : Dom 2 0 true := ⟨935,by decide⟩
private def p941 : Dom 2 0 true := ⟨941,by decide⟩
private def p945 : Dom 2 0 true := ⟨945,by decide⟩
private def p947 : Dom 2 0 true := ⟨947,by decide⟩
private def p949 : Dom 2 0 true := ⟨949,by decide⟩
private def p953 : Dom 2 0 true := ⟨953,by decide⟩
private def p959 : Dom 2 0 true := ⟨959,by decide⟩
private def p970 : Dom 2 0 true := ⟨970,by decide⟩
private def p971 : Dom 2 0 true := ⟨971,by decide⟩
private def p1022 : Dom 2 0 true := ⟨1022,by decide⟩
private def blocks : List (Block (Dom 2 0 true)) := [
  [(p181,p370),(p638,p953)],
  [(p171,p179),(p322,p346)],
  [(p173,p309),(p575,p935)],
  [(p161,p191),(p555,p565)],
  [(p33,p423),(p569,p959)],
  [(p289,p435),(p831,p941)],
  [(p545,p683),(p827,p945)],
  [(p94,p466),(p710,p842)],
  [(p53,p63),(p947,p953)],
  [(p301,p478),(p557,p734)],
  [(p210,p427),(p691,p970)],
  [(p167,p202),(p427,p454)],
  [(p66,p189),(p297,p470)],
  [(p49,p350),(p602,p821)],
  [(p218,p295),(p699,p838)],
  [(p299,p315),(p710,p726)],
  [(p122,p163),(p622,p695)],
  [(p66,p222),(p309,p425)],
  [(p106,p183),(p299,p502)],
  [(p177,p441),(p553,p801)],
  [(p94,p326),(p685,p949)],
  [(p98,p506),(p614,p1022)],
  [(p183,p419),(p567,p803)],
  [(p79,p377),(p765,p971)]]
theorem hard : HardOne (@project 2 0 true) (query 24) := by
  apply check_hard _ _ blocks <;> decide
end B201_24
end C03FiveFormal
