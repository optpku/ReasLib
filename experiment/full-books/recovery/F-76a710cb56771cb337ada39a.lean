import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_9
import ReasLib.Data.NNReal.FiniteSum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_76a710cb56771cb337ada39a



                                                                               

open scoped BigOperators

section

variable {m : ℕ} [NeZero m]

                                                                                                    

lemma recovered_0 (a : Fin m → NNReal) :
    Finset.univ.sup' Finset.univ_nonempty a ≤ ∑ i, a i := by
  first
  | exact _root_.NNReal.sup'_le_sum_univ
  | exact _root_.NNReal.sup'_le_sum_univ (a := a)
  | solve | apply _root_.NNReal.sup'_le_sum_univ <;> assumption
  | solve | symm; apply _root_.NNReal.sup'_le_sum_univ <;> assumption

#print axioms recovered_0

lemma recovered_1 (a : Fin m → NNReal) :
    ∑ i, a i ≤
      ((Finset.univ : Finset (Fin m)).card : ℕ) •
        Finset.univ.sup' Finset.univ_nonempty a := by
  first
  | exact _root_.NNReal.sum_le_card_nsmul_sup'_univ
  | exact _root_.NNReal.sum_le_card_nsmul_sup'_univ (a := a)
  | solve | apply _root_.NNReal.sum_le_card_nsmul_sup'_univ <;> assumption
  | solve | symm; apply _root_.NNReal.sum_le_card_nsmul_sup'_univ <;> assumption

#print axioms recovered_1

theorem recovered_2
    (a : Fin m → NNReal)
    (hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty a) :
    (∑ i, a i) / (Finset.univ.sup' Finset.univ_nonempty a) ∈ Set.Icc (1 : NNReal) m := by
  first
  | exact _root_.NNReal.sum_div_max_mem_Icc
  | exact _root_.NNReal.sum_div_max_mem_Icc (a := a) (hmax_pos := hmax_pos)
  | solve | apply _root_.NNReal.sum_div_max_mem_Icc <;> assumption
  | solve | symm; apply _root_.NNReal.sum_div_max_mem_Icc <;> assumption

#print axioms recovered_2
end



end Recovery_F_76a710cb56771cb337ada39a
