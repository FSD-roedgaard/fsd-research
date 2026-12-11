import Cases200
import Cases201
import Cases210
import Cases211
import Cases220
import Cases221
import Cases230
import Cases231
import Cases300
import Cases301
import Cases310
import Cases311
import Cases320
import Cases321
import Cases400
import Cases401
import Cases410
import Cases411
import Cases500
import Cases501
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
namespace C03FiveFormal
open C01 C03DomainHelper
def selected : Nat → List Nat
  | 2 => [5,24]
  | 3 => [9,18]
  | 4 => [3,21]
  | 5 => [3,5,10]
  | _ => []
theorem selected_hard (w s q : Nat) (e : Bool) (lo : 2 ≤ w) (hi : w ≤ 5)
    (hs : s ≤ 5-w) (sel : q ∈ selected w) :
    HardOne (@project w s e) (query q) := by
  have weights : w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases weights with rfl | rfl | rfl | rfl
  · have shifts : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    rcases shifts with rfl | rfl | rfl | rfl
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B200_5.hard
        · exact B200_24.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B201_5.hard
        · exact B201_24.hard
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B210_5.hard
        · exact B210_24.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B211_5.hard
        · exact B211_24.hard
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B220_5.hard
        · exact B220_24.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B221_5.hard
        · exact B221_24.hard
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B230_5.hard
        · exact B230_24.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B231_5.hard
        · exact B231_24.hard
  · have shifts : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases shifts with rfl | rfl | rfl
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B300_9.hard
        · exact B300_18.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B301_9.hard
        · exact B301_18.hard
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B310_9.hard
        · exact B310_18.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B311_9.hard
        · exact B311_18.hard
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B320_9.hard
        · exact B320_18.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B321_9.hard
        · exact B321_18.hard
  · have shifts : s=0 ∨ s=1 := by omega
    rcases shifts with rfl | rfl
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B400_3.hard
        · exact B400_21.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B401_3.hard
        · exact B401_21.hard
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B410_3.hard
        · exact B410_21.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl
        · exact B411_3.hard
        · exact B411_21.hard
  · have shifts : s=0 := by omega
    rcases shifts with rfl
    · cases e with
      | false =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl | rfl
        · exact B500_3.hard
        · exact B500_5.hard
        · exact B500_10.hard
      | true =>
        simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at sel
        rcases sel with rfl | rfl | rfl
        · exact B501_3.hard
        · exact B501_5.hard
        · exact B501_10.hard

/-- Common raw residual over each complete promise, obtained from actual one-AND circuits. -/
theorem selected_residual {w s : Nat} {e : Bool}
    (h : Wire (Dom w s e)) (lo : 2 ≤ w) (hi : w ≤ 5) (hs : s ≤ 5-w)
    (q : Nat) (sel : q ∈ selected w)
    (on : Can (withCache (RawOn project) [h]) 1 (query q)) :
    ∃ a b r, Aff 10 a ∧ Aff 10 b ∧ Aff 10 r ∧
      ∀ x : Dom w s e, (h x ^^ query q x) = (r (project x) ^^ (a (project x) && b (project x))) :=
  one_helper_raw_residual project h (query q) (selected_hard w s q e lo hi hs sel) on

#print axioms selected_hard
#print axioms selected_residual
end C03FiveFormal
