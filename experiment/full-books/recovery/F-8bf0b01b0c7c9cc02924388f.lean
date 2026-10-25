import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8bf0b01b0c7c9cc02924388f



section Chap01
section Section04

                                                                                 
                                                                                     
          

theorem recovered_0 (I : Set ℝ) :
    (Set.OrdConnected I ∧ ∃ a c, a ≠ c ∧ a ∈ I ∧ c ∈ I) ↔
      (∃ a c, a ≠ c ∧ a ∈ I ∧ c ∈ I) ∧
        (∀ {a c b}, a ∈ I → c ∈ I → a < b → b < c → b ∈ I) := by
  first
  | exact _root_.interval_real_iff_two_points_and_between
  | exact _root_.interval_real_iff_two_points_and_between (I := I)
  | solve | apply _root_.interval_real_iff_two_points_and_between <;> assumption
  | solve | symm; apply _root_.interval_real_iff_two_points_and_between <;> assumption

#print axioms recovered_0

theorem recovered_1 : Uncountable ℝ := by
  first
  | exact _root_.cantor_real_uncountable
  | solve | apply _root_.cantor_real_uncountable <;> assumption
  | solve | symm; apply _root_.cantor_real_uncountable <;> assumption

#print axioms recovered_1
end Section04
end Chap01



end Recovery_F_8bf0b01b0c7c9cc02924388f
