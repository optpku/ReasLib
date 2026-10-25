import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_34
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Convex.Softmax
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e6ccfb940e4c1136af9db27b








                                                                               

open scoped BigOperators

noncomputable section

                                                                                               
                                                                                       
                                                                                  
                                                                                           
                                                                                              
                                                                            
                                                                                            
                                

section

variable {n : ℕ}

                                                                                                

def recovered_0 (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (y i) / ∑ j, Real.exp (y j)

                                
                                                                                

example : @recovered_0 = (by first | exact @_root_.softmax_point | (apply _root_.softmax_point <;> assumption) | (intros; apply _root_.softmax_point <;> assumption)) := rfl
#print axioms recovered_0
abbrev softmax_point (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (y i) / ∑ j, Real.exp (y j)

                                
                                                                                

def recovered_1 (y x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i) - ∑ i, y i * x i

                                                                  

example : @recovered_1 = (by first | exact @_root_.entropy_linear_objective | (apply _root_.entropy_linear_objective <;> assumption) | (intros; apply _root_.entropy_linear_objective <;> assumption)) := rfl
#print axioms recovered_1
abbrev entropy_linear_objective (y x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i) - ∑ i, y i * x i

                                                                  

theorem recovered_2 (y : Fin n → ℝ) (i : Fin n) :
    0 < softmax_point y i := by
  first
  | exact _root_.softmax_point_pos
  | exact _root_.softmax_point_pos (y := y) (i := i)
  | solve | apply _root_.softmax_point_pos <;> assumption
  | solve | symm; apply _root_.softmax_point_pos <;> assumption

#print axioms recovered_2
alias «softmax_point_pos» := recovered_2

@[simp] theorem recovered_3 [NeZero n] (y : Fin n → ℝ) :
    ∑ i, softmax_point y i = 1 := by
  first
  | exact _root_.sum_softmax_point
  | exact _root_.sum_softmax_point (y := y)
  | solve | apply _root_.sum_softmax_point <;> assumption
  | solve | symm; apply _root_.sum_softmax_point <;> assumption

#print axioms recovered_3
alias «sum_softmax_point» := recovered_3

theorem recovered_4 [NeZero n] (y : Fin n → ℝ) :
    softmax_point y ∈ stdSimplex ℝ (Fin n) := by
  first
  | exact _root_.softmax_point_mem_stdSimplex
  | exact _root_.softmax_point_mem_stdSimplex (y := y)
  | solve | apply _root_.softmax_point_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.softmax_point_mem_stdSimplex <;> assumption

#print axioms recovered_4
alias «softmax_point_mem_stdSimplex» := recovered_4

theorem recovered_5 (y : Fin n → ℝ) (c : ℝ) :
    softmax_point (fun i ↦ y i + c) = softmax_point y := by
  first
  | exact _root_.softmax_point_add_const
  | exact _root_.softmax_point_add_const (y := y) (c := c)
  | solve | apply _root_.softmax_point_add_const <;> assumption
  | solve | symm; apply _root_.softmax_point_add_const <;> assumption

#print axioms recovered_5
alias «softmax_point_add_const» := recovered_5

lemma recovered_6 {x : Fin n → ℝ} (hx : x ∈ stdSimplex ℝ (Fin n)) : NeZero n := by
  first
  | exact _root_.neZero_of_mem_stdSimplex
  | exact _root_.neZero_of_mem_stdSimplex (x := x) (hx := hx)
  | solve | apply _root_.neZero_of_mem_stdSimplex <;> assumption
  | solve | symm; apply _root_.neZero_of_mem_stdSimplex <;> assumption

#print axioms recovered_6
alias «neZero_of_mem_stdSimplex» := recovered_6

lemma recovered_7 (y : Fin n → ℝ) (i : Fin n) :
    Real.log (softmax_point y i) = y i - Real.log (∑ j, Real.exp (y j)) := by
  first
  | exact _root_.softmax_point_log
  | exact _root_.softmax_point_log (y := y) (i := i)
  | solve | apply _root_.softmax_point_log <;> assumption
  | solve | symm; apply _root_.softmax_point_log <;> assumption

#print axioms recovered_7
alias «softmax_point_log» := recovered_7

lemma recovered_8 [NeZero n] (y : Fin n → ℝ) :
    entropy_linear_objective y (softmax_point y) = -Real.log (∑ j, Real.exp (y j)) := by
  first
  | exact _root_.entropyLinearObjective_softmax_eq_negLogSumExp
  | exact _root_.entropyLinearObjective_softmax_eq_negLogSumExp (y := y)
  | solve | apply _root_.entropyLinearObjective_softmax_eq_negLogSumExp <;> assumption
  | solve | symm; apply _root_.entropyLinearObjective_softmax_eq_negLogSumExp <;> assumption

#print axioms recovered_8
alias «entropyLinearObjective_softmax_eq_negLogSumExp» := recovered_8

lemma recovered_9
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    entropy_linear_objective y (softmax_point y) - entropy_linear_objective y x =
      ∑ i, x i * Real.log (softmax_point y i / x i) := by
  first
  | exact _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio
  | exact _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio (y := y) (x := x) (hx := hx)
  | solve | apply _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio <;> assumption
  | solve | symm; apply _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio <;> assumption

#print axioms recovered_9
alias «entropyLinearObjective_softmaxGap_eq_sumLogRatio» := recovered_9

lemma recovered_10
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    Real.log (∏ i, (softmax_point y i / x i) ^ x i) =
      ∑ i, x i * Real.log (softmax_point y i / x i) := by
  first
  | exact _root_.softmaxRatio_logProd_eq_sumLogRatio
  | exact _root_.softmaxRatio_logProd_eq_sumLogRatio (y := y) (x := x) (hx := hx)
  | solve | apply _root_.softmaxRatio_logProd_eq_sumLogRatio <;> assumption
  | solve | symm; apply _root_.softmaxRatio_logProd_eq_sumLogRatio <;> assumption

#print axioms recovered_10
alias «softmaxRatio_logProd_eq_sumLogRatio» := recovered_10

lemma recovered_11
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    ∑ i, x i * (softmax_point y i / x i) ≤ 1 := by
  first
  | exact _root_.softmaxRatio_arithMean_le_one
  | exact _root_.softmaxRatio_arithMean_le_one (y := y) (x := x) (hx := hx)
  | solve | apply _root_.softmaxRatio_arithMean_le_one <;> assumption
  | solve | symm; apply _root_.softmaxRatio_arithMean_le_one <;> assumption

#print axioms recovered_11
alias «softmaxRatio_arithMean_le_one» := recovered_11

lemma recovered_12
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    entropy_linear_objective y (softmax_point y) ≤ entropy_linear_objective y x := by
  first
  | exact _root_.entropyLinearObjective_softmax_le
  | exact _root_.entropyLinearObjective_softmax_le (y := y) (x := x) (hx := hx)
  | solve | apply _root_.entropyLinearObjective_softmax_le <;> assumption
  | solve | symm; apply _root_.entropyLinearObjective_softmax_le <;> assumption

#print axioms recovered_12
alias «entropyLinearObjective_softmax_le» := recovered_12

lemma recovered_13
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n))
    (heq : entropy_linear_objective y x = entropy_linear_objective y (softmax_point y)) :
    x = softmax_point y := by
  letI : NeZero n := neZero_of_mem_stdSimplex hx
  let z : Fin n → ℝ := fun i ↦ softmax_point y i / x i
  have hz_nonneg : ∀ i ∈ Finset.univ, 0 ≤ z i := by
    intro i _
    by_cases hxi : x i = 0
    · simp [z, hxi]
    · exact div_nonneg (le_of_lt (softmax_point_pos y i)) (hx.1 i)
  have hterm_eq : ∀ i : Fin n, x i ≠ 0 → x i * z i = softmax_point y i := by
    intro i hxi
                                                                                 
    calc
      x i * z i = (x i * (x i)⁻¹) * softmax_point y i := by
        dsimp [z]
        rw [div_eq_mul_inv]
        ac_rfl
      _ = softmax_point y i := by
        rw [mul_inv_cancel₀ hxi, one_mul]
  have hgeom_le :
      ∏ i, z i ^ x i ≤ ∑ i, x i * z i := by
    exact Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) x z
      (fun i _ ↦ hx.1 i) hx.2 hz_nonneg
  have hprod_pos : 0 < ∏ i, z i ^ x i := by
    refine Finset.prod_pos ?_
    intro i _
    by_cases hxi : x i = 0
    · simp [z, hxi]
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
      exact Real.rpow_pos_of_pos (div_pos (softmax_point_pos y i) hxi_pos) _
  have hgap_zero : ∑ i, x i * Real.log (softmax_point y i / x i) = 0 := by
                                                                          
    rw [← entropyLinearObjective_softmaxGap_eq_sumLogRatio (y := y) (x := x) hx, heq, sub_self]
  have hprod_eq_one : ∏ i, z i ^ x i = 1 := by
    apply Real.eq_one_of_pos_of_log_eq_zero hprod_pos
    rw [softmaxRatio_logProd_eq_sumLogRatio (y := y) (x := x) hx]
    simpa [z] using hgap_zero
  have harith_eq_one : ∑ i, x i * z i = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [z] using softmaxRatio_arithMean_le_one (y := y) (x := x) hx
    · calc
        1 = ∏ i, z i ^ x i := hprod_eq_one.symm
        _ ≤ ∑ i, x i * z i := hgeom_le
  have hgeom_eq :
      ∏ i, z i ^ x i = ∑ i, x i * z i := by
    rw [hprod_eq_one, harith_eq_one]
  have hz_eq_one : ∀ i : Fin n, x i ≠ 0 → z i = 1 := by
    intro i hxi
    have hconst :=
      (Real.geom_mean_eq_arith_mean_weighted_iff (s := Finset.univ) x z
        (fun j _ ↦ hx.1 j) hx.2 hz_nonneg).mp hgeom_eq i (by simp) hxi
    simpa [z, harith_eq_one] using hconst
  have hx_nonzero : ∀ i : Fin n, x i ≠ 0 := by
    intro i
    by_contra hxi
    have harith_lt : ∑ j, x j * z j < 1 := by
      let s : Finset (Fin n) := Finset.univ.erase i
      have hsum_erase_raw :
          s.sum (fun j ↦ x j * z j) + x i * z i = ∑ j, x j * z j := by
        dsimp [s]
        simpa using
          (Finset.sum_erase_add (s := Finset.univ) (f := fun j ↦ x j * z j) i (Finset.mem_univ i))
      have hsum_erase : (∑ j, x j * z j) = s.sum (fun j ↦ x j * z j) := by
        rw [← hsum_erase_raw]
        simp [z, hxi]
      have hsoft_sum_raw :
          s.sum (fun j ↦ softmax_point y j) + softmax_point y i = ∑ j, softmax_point y j := by
        dsimp [s]
        simpa using
          (Finset.sum_erase_add (s := Finset.univ) (f := fun j ↦ softmax_point y j) i
            (Finset.mem_univ i))
      calc
        ∑ j, x j * z j = s.sum (fun j ↦ x j * z j) := hsum_erase
        _ ≤ s.sum (fun j ↦ softmax_point y j) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          by_cases hxj : x j = 0
          · simp [z, hxj, le_of_lt (softmax_point_pos y j)]
          · simpa [hterm_eq j hxj]
        _ < 1 := by
          calc
            s.sum (fun j ↦ softmax_point y j)
                < s.sum (fun j ↦ softmax_point y j) + softmax_point y i := by
                    linarith [softmax_point_pos y i]
            _ = ∑ j, softmax_point y j := by
                  exact hsoft_sum_raw
            _ = 1 := sum_softmax_point y
    have : ¬ ((∑ j, x j * z j) < 1) := by
      simpa [harith_eq_one]
    exact this harith_lt
                                                                                                       
  ext i
  have hxi : x i ≠ 0 := hx_nonzero i
  have hcoord : softmax_point y i = x i := by
    have hcoord' : softmax_point y i = 1 * x i := by
      exact (div_eq_iff hxi).mp (by simpa [z] using hz_eq_one i hxi)
    simpa using hcoord'
  exact hcoord.symm
#print axioms recovered_13
alias «eq_softmax_of_memStdSimplex_of_entropyLinearObjective_eq_softmax» := recovered_13

theorem recovered_14
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    ∀ i, 0 < xstar i := by
  first
  | exact _root_.isMinOn_stdSimplex_entropyLinearObjective_pos
  | exact _root_.isMinOn_stdSimplex_entropyLinearObjective_pos (y := y) (xstar := xstar) (hxstar_mem := hxstar_mem) (hmin := hmin)
  | solve | apply _root_.isMinOn_stdSimplex_entropyLinearObjective_pos <;> assumption
  | solve | symm; apply _root_.isMinOn_stdSimplex_entropyLinearObjective_pos <;> assumption

#print axioms recovered_14
alias «isMinOn_stdSimplex_entropyLinearObjective_pos» := recovered_14

theorem recovered_15
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hxstar_pos : ∀ i, 0 < xstar i)
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    xstar = softmax_point y := by
  first
  | exact _root_.softmax_eq_of_min_pos
  | exact _root_.softmax_eq_of_min_pos (y := y) (xstar := xstar) (hxstar_mem := hxstar_mem) (hxstar_pos := hxstar_pos) (hmin := hmin)
  | solve | apply _root_.softmax_eq_of_min_pos <;> assumption
  | solve | symm; apply _root_.softmax_eq_of_min_pos <;> assumption

#print axioms recovered_15
alias «eq_softmax_of_isMinOn_stdSimplex_entropyLinearObjective» := recovered_15

theorem recovered_16
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    xstar = softmax_point y := by
                                                                                                 
  exact
    eq_softmax_of_isMinOn_stdSimplex_entropyLinearObjective (y := y) (xstar := xstar)
      hxstar_mem
      (isMinOn_stdSimplex_entropyLinearObjective_pos (y := y) (xstar := xstar) hxstar_mem hmin)
      hmin
#print axioms recovered_16
alias «eq_softmax_of_mem_stdSimplex_and_isMinOn_stdSimplex_entropyLinearObjective» := recovered_16
end


end


end Recovery_F_e6ccfb940e4c1136af9db27b
