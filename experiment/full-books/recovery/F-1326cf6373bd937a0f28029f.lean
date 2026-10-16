import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section05
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1326cf6373bd937a0f28029f




section Chap05
section Section05

/-  Helper for Theorem 5.5.1: the Fourier series of `f` viewed in `L²` has the
expected coefficient formula and sums to `toLp f`. -/

lemma recovered_0
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum
      (fun n : ℤ => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n))
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
  first
  | exact _root_.helperForTheorem_5_5_1_hasSum_fourier_series_toLp
  | solve | apply _root_.helperForTheorem_5_5_1_hasSum_fourier_series_toLp <;> assumption

#print axioms recovered_0

lemma recovered_1 :
    Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := by
  first
  | exact _root_.helperForTheorem_5_5_1_tendsto_symmetricIntegerWindows
  | solve | apply _root_.helperForTheorem_5_5_1_tendsto_symmetricIntegerWindows <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n)))
      Filter.atTop
      (nhds (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)) := by
  first
  | exact _root_.helperForTheorem_5_5_1_tendsto_partialSums_in_Lp
  | solve | apply _root_.helperForTheorem_5_5_1_tendsto_partialSums_in_Lp <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n)))‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForTheorem_5_5_1_normError_tendsto_zero
  | solve | apply _root_.helperForTheorem_5_5_1_normError_tendsto_zero <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n)))‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.fourier_series_tendsto_in_L2
  | solve | apply _root_.fourier_series_tendsto_in_L2 <;> assumption

#print axioms recovered_4

lemma recovered_5
    (f : C(AddCircle (1 : ℝ), ℂ))
    (habs : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    Summable (fun n : ℤ => fourierCoeff f n) := by
  first
  | exact _root_.helperForTheorem_5_5_3_summable_fourierCoeff
  | solve | apply _root_.helperForTheorem_5_5_3_summable_fourierCoeff <;> assumption

#print axioms recovered_5

lemma recovered_6
    (f : C(AddCircle (1 : ℝ), ℂ))
    (hcoeff : Summable (fun n : ℤ => fourierCoeff f n)) :
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))
      Filter.atTop
      (nhds f) := by
  first
  | exact _root_.helperForTheorem_5_5_3_tendsto_symmetricPartialSums
  | solve | apply _root_.helperForTheorem_5_5_3_tendsto_symmetricPartialSums <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : C(AddCircle (1 : ℝ), ℂ))
    (hpartial :
      Filter.Tendsto
        (fun N : ℕ =>
          Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))
        Filter.atTop
        (nhds f)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖f -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))‖)
      Filter.atTop
      (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForTheorem_5_5_3_normError_tendsto_zero
  | solve | apply _root_.helperForTheorem_5_5_3_normError_tendsto_zero <;> assumption

#print axioms recovered_7

theorem recovered_8
    (f : C(AddCircle (1 : ℝ), ℂ))
    (habs : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖f -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.fourier_series_tendsto_uniform_of_summable_fourierCoefficients
  | solve | apply _root_.fourier_series_tendsto_uniform_of_summable_fourierCoefficients <;> assumption

#print axioms recovered_8

lemma recovered_9
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum
      (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2)
      (∫ t : AddCircle (1 : ℝ),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) t‖ ^ 2
          ∂AddCircle.haarAddCircle) := by
  first
  | exact _root_.helperForTheorem_5_5_4_hasSum_sq_fourierCoeff_toLp
  | solve | apply _root_.helperForTheorem_5_5_4_hasSum_sq_fourierCoeff_toLp <;> assumption

#print axioms recovered_9

lemma recovered_10
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 =
      ∫ t : AddCircle (1 : ℝ),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) t‖ ^ 2
          ∂AddCircle.haarAddCircle := by
  first
  | exact _root_.helperForTheorem_5_5_4_normSq_toLp_eq_integral_normSq
  | solve | apply _root_.helperForTheorem_5_5_4_normSq_toLp_eq_integral_normSq <;> assumption

#print axioms recovered_10

lemma recovered_11
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 := by
  first
  | exact _root_.helperForTheorem_5_5_4_tsum_sq_fourierCoeff_eq_normSq
  | solve | apply _root_.helperForTheorem_5_5_4_tsum_sq_fourierCoeff_eq_normSq <;> assumption

#print axioms recovered_11

lemma recovered_12
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
  first
  | exact _root_.helperForTheorem_5_5_4_summable_sq_fourierCoeff
  | solve | apply _root_.helperForTheorem_5_5_4_summable_sq_fourierCoeff <;> assumption

#print axioms recovered_12

theorem recovered_13
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) ∧
      ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 =
        ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 := by
  first
  | exact _root_.continuousMap_norm_sq_eq_tsum_sq_fourierCoeff
  | solve | apply _root_.continuousMap_norm_sq_eq_tsum_sq_fourierCoeff <;> assumption

#print axioms recovered_13
end Section05
end Chap05



end Recovery_F_1326cf6373bd937a0f28029f
