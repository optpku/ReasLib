import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section01
import ReasLib.Analysis.Analytic.RealPowerSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0f3c9872c41e5b766da4fe8d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap04
section Section01

                                                                                                                                                                                                                                                                     


noncomputable def FormalPowerSeriesCenteredAt.recovered_1 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) : ENNReal :=
  (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius

                                                                                                                        

example : @FormalPowerSeriesCenteredAt.recovered_1 = (by first | exact @_root_.FormalPowerSeriesCenteredAt.radiusOfConvergence | (apply _root_.FormalPowerSeriesCenteredAt.radiusOfConvergence <;> assumption) | (intros; apply _root_.FormalPowerSeriesCenteredAt.radiusOfConvergence <;> assumption)) := rfl
#print axioms FormalPowerSeriesCenteredAt.recovered_1

lemma FormalPowerSeriesCenteredAt.recovered_2 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) :
    f.radiusOfConvergence = (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius (a := a) (f := f)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_2

noncomputable def recovered_3 (x : {x : ℝ // x ≠ 1}) : ℝ :=
  1 / (1 - (x : ℝ))

                                                 

example : @recovered_3 = (by first | exact @_root_.reciprocalOneSub | (apply _root_.reciprocalOneSub <;> assumption) | (intros; apply _root_.reciprocalOneSub <;> assumption)) := rfl
#print axioms recovered_3

lemma recovered_4 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : x ≠ 1 := by
  first
  | exact _root_.ne_one_of_mem_Ioo_neg_one_one
  | exact _root_.ne_one_of_mem_Ioo_neg_one_one (x := x) (hx := hx)
  | solve | apply _root_.ne_one_of_mem_Ioo_neg_one_one <;> assumption
  | solve | symm; apply _root_.ne_one_of_mem_Ioo_neg_one_one <;> assumption

#print axioms recovered_4

noncomputable def recovered_5 : ℝ → ℝ :=
  fun y => 1 / (1 - y)

                                                                        

example : @recovered_5 = (by first | exact @_root_.reciprocalOneSub_ext | (apply _root_.reciprocalOneSub_ext <;> assumption) | (intros; apply _root_.reciprocalOneSub_ext <;> assumption)) := rfl
#print axioms recovered_5

lemma recovered_6 (x : ℝ) (hx : x ≠ 1) :
    reciprocalOneSub_ext x = reciprocalOneSub ⟨x, hx⟩ := by
  first
  | exact _root_.reciprocalOneSub_ext_eq
  | exact _root_.reciprocalOneSub_ext_eq (x := x) (hx := hx)
  | solve | apply _root_.reciprocalOneSub_ext_eq <;> assumption
  | solve | symm; apply _root_.reciprocalOneSub_ext_eq <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    (∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (-1 : ℝ) 1,
      (∑' n : ℕ, x ^ n) = 1 / (1 - x)
      ∧ 1 / (1 - x) = reciprocalOneSub_ext x)
    ∧ AnalyticAt ℝ reciprocalOneSub_ext 0 := by
  first
  | exact _root_.geometric_series_eq_reciprocalOneSub_and_analyticAt_zero
  | solve | apply _root_.geometric_series_eq_reciprocalOneSub_and_analyticAt_zero <;> assumption
  | solve | symm; apply _root_.geometric_series_eq_reciprocalOneSub_and_analyticAt_zero <;> assumption

#print axioms recovered_7

lemma recovered_8 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) : x ≠ 1 := by
  first
  | exact _root_.ne_one_of_mem_Ioo_one_three
  | exact _root_.ne_one_of_mem_Ioo_one_three (x := x) (hx := hx)
  | solve | apply _root_.ne_one_of_mem_Ioo_one_three <;> assumption
  | solve | symm; apply _root_.ne_one_of_mem_Ioo_one_three <;> assumption

#print axioms recovered_8

lemma recovered_9 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    |x - 2| < 1 := by
  first
  | exact _root_.helperForLemma_4_1_2_abs_shift_lt_one
  | exact _root_.helperForLemma_4_1_2_abs_shift_lt_one (x := x) (hx := hx)
  | solve | apply _root_.helperForLemma_4_1_2_abs_shift_lt_one <;> assumption
  | solve | symm; apply _root_.helperForLemma_4_1_2_abs_shift_lt_one <;> assumption

#print axioms recovered_9

lemma recovered_10 (x : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n = -((((-1 : ℝ) * (x - 2)) ^ n)) := by
  first
  | exact _root_.helperForLemma_4_1_2_alternating_term_as_neg_geometric
  | exact _root_.helperForLemma_4_1_2_alternating_term_as_neg_geometric (x := x) (n := n)
  | solve | apply _root_.helperForLemma_4_1_2_alternating_term_as_neg_geometric <;> assumption
  | solve | symm; apply _root_.helperForLemma_4_1_2_alternating_term_as_neg_geometric <;> assumption

#print axioms recovered_10

lemma recovered_11 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x) := by
  first
  | exact _root_.helperForLemma_4_1_2_tsum_identity
  | exact _root_.helperForLemma_4_1_2_tsum_identity (x := x) (hx := hx)
  | solve | apply _root_.helperForLemma_4_1_2_tsum_identity <;> assumption
  | solve | symm; apply _root_.helperForLemma_4_1_2_tsum_identity <;> assumption

#print axioms recovered_11

lemma recovered_12 : AnalyticAt ℝ reciprocalOneSub_ext 2 := by
  first
  | exact _root_.helperForLemma_4_1_2_analyticAt_two
  | solve | apply _root_.helperForLemma_4_1_2_analyticAt_two <;> assumption
  | solve | symm; apply _root_.helperForLemma_4_1_2_analyticAt_two <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    (∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (1 : ℝ) 3,
      (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x)
      ∧ 1 / (1 - x) = reciprocalOneSub ⟨x, ne_one_of_mem_Ioo_one_three hx⟩)
    ∧ AnalyticAt ℝ reciprocalOneSub_ext 2 := by
  first
  | exact _root_.shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two
  | solve | apply _root_.shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two <;> assumption
  | solve | symm; apply _root_.shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two <;> assumption

#print axioms recovered_13

lemma FormalPowerSeriesCenteredAt.recovered_14
    {a : ℝ} (p : FormalMultilinearSeries ℝ ℝ ℝ) (hpos : 0 < p.radius) :
    HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall (a := a) (p := p) (hpos := hpos)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_14

lemma FormalPowerSeriesCenteredAt.recovered_15
    {a r : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hrR : ENNReal.ofReal r < f.radiusOfConvergence) :
    ∃ ρ : NNReal, ENNReal.ofReal r < (ρ : ENNReal) ∧ (ρ : ENNReal) < f.radiusOfConvergence := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius (a := a) (r := r) (f := f) (hrR := hrR)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_15

lemma FormalPowerSeriesCenteredAt.recovered_16
    {a r ρ : ℝ} (hrρ : r < ρ) :
    Set.Icc (a - r) (a + r) ⊆ Metric.ball a ρ := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball (a := a) (r := r) (ρ := ρ) (hrρ := hrρ)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_16

lemma FormalPowerSeriesCenteredAt.recovered_17
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    ((fun N x => (FormalMultilinearSeries.ofScalars ℝ f.coeff).partialSum N (x - a)) =
      (fun N x => (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n)))
    ∧
    ((fun x => (FormalMultilinearSeries.ofScalars ℝ f.coeff).sum (x - a)) =
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_rewriteSeriesForms
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_rewriteSeriesForms (a := a) (f := f)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_rewriteSeriesForms <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_rewriteSeriesForms <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_17

lemma FormalPowerSeriesCenteredAt.recovered_18
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius (a := a) (x := x) (f := f) (hx := hx)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_18

lemma FormalPowerSeriesCenteredAt.recovered_19 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) :
    f.radiusOfConvergence = (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius (a := a) (f := f)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_19

lemma FormalPowerSeriesCenteredAt.recovered_20
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    Filter.Tendsto (fun n : ℕ => ‖f.coeff n‖ * ‖x - a‖ ^ n) Filter.atTop (nhds 0) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable (a := a) (x := x) (f := f) (hs := hs)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_20

lemma FormalPowerSeriesCenteredAt.recovered_21
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    ENNReal.ofReal |x - a| ≤ f.radiusOfConvergence := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable (a := a) (x := x) (f := f) (hs := hs)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_21

theorem FormalPowerSeriesCenteredAt.recovered_22 {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : f.radiusOfConvergence < ENNReal.ofReal |x - a|) :
    ¬Summable (fun n : ℕ => f.coeff n * (x - a) ^ n) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.diverges_outside_radius
  | exact _root_.FormalPowerSeriesCenteredAt.diverges_outside_radius (a := a) (x := x) (f := f) (hx := hx)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.diverges_outside_radius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.diverges_outside_radius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_22

theorem FormalPowerSeriesCenteredAt.recovered_23 {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    Summable (fun n : ℕ => |f.coeff n * (x - a) ^ n|) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius
  | exact _root_.FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius (a := a) (x := x) (f := f) (hx := hx)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_23

theorem FormalPowerSeriesCenteredAt.recovered_24 {a r : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < f.radiusOfConvergence) :
    TendstoUniformlyOn
        (fun N x => (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n))
        (fun x => ∑' n, f.coeff n * (x - a) ^ n)
        Filter.atTop
        (Set.Icc (a - r) (a + r))
      ∧
      ∀ x : ℝ,
        ENNReal.ofReal |x - a| < f.radiusOfConvergence →
          ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals
  | exact _root_.FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals (a := a) (r := r) (f := f) (hr0 := hr0) (hrR := hrR)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_24

lemma FormalPowerSeriesCenteredAt.recovered_25
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    Metric.eball a (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius =
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet (a := a) (f := f)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_25

lemma FormalPowerSeriesCenteredAt.recovered_26
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    HasFPowerSeriesOnBall
      (fun x => deriv (fun y => (FormalMultilinearSeries.ofScalars ℝ f.coeff).sum (y - a)) x)
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ f.coeff).derivSeries)))
      a
      (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_derivHasFPowerSeriesOnBall
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_derivHasFPowerSeriesOnBall (a := a) (f := f) (hRpos := hRpos)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_derivHasFPowerSeriesOnBall <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_derivHasFPowerSeriesOnBall <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_26

lemma FormalPowerSeriesCenteredAt.recovered_27
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    (fun N x =>
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ f.coeff).derivSeries)).partialSum N (x - a)))
      =
    (fun N x =>
      (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n)) ) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_rewriteDerivedPartialSums
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_rewriteDerivedPartialSums (a := a) (f := f)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_rewriteDerivedPartialSums <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_rewriteDerivedPartialSums <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_27

lemma FormalPowerSeriesCenteredAt.recovered_28
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius (a := a) (f := f) (hRpos := hRpos)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_28

theorem FormalPowerSeriesCenteredAt.recovered_29 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}
    ∧
      ∀ r : ℝ,
        0 < r →
          ENNReal.ofReal r < f.radiusOfConvergence →
            TendstoUniformlyOn
              (fun N x => (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n))
              )
              (fun x => deriv (fun y => ∑' n, f.coeff n * (y - a) ^ n) x)
              Filter.atTop
              (Set.Icc (a - r) (a + r)) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series
  | exact _root_.FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series (a := a) (f := f) (hRpos := hRpos)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_29

lemma FormalPowerSeriesCenteredAt.recovered_30
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    ENNReal.ofReal |y - a| < f.radiusOfConvergence
      ∧ ENNReal.ofReal |z - a| < f.radiusOfConvergence := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds (a := a) (y := y) (z := z) (f := f) (hsub := hsub)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_30

lemma FormalPowerSeriesCenteredAt.recovered_31
    {a y z x : ℝ} (hx : x ∈ Set.uIcc y z) :
    |x - a| ≤ max |y - a| |z - a| := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint (a := a) (y := y) (z := z) (x := x) (hx := hx)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_31

lemma FormalPowerSeriesCenteredAt.recovered_32
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) :
    Continuous (fun x : ℝ => f.coeff n * (x - a) ^ n) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous (a := a) (f := f) (n := n)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_32

noncomputable def FormalPowerSeriesCenteredAt.recovered_33
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x => f.coeff n * (x - a) ^ n,
    FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous (a := a) f n⟩

                                                                                                                 

example : @FormalPowerSeriesCenteredAt.recovered_33 = (by first | exact @_root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap | (apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap <;> assumption) | (intros; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap <;> assumption)) := rfl
#print axioms FormalPowerSeriesCenteredAt.recovered_33

lemma FormalPowerSeriesCenteredAt.recovered_34
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    Summable (fun n : ℕ =>
      ‖(FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap (a := a) f n).restrict
        (⟨Set.uIcc y z, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms (a := a) (y := y) (z := z) (f := f) (hsub := hsub)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_34

lemma FormalPowerSeriesCenteredAt.recovered_35
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) :
    (∫ x in y..z, f.coeff n * (x - a) ^ n)
      = f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula (a := a) (y := y) (z := z) (f := f) (n := n)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_35

theorem FormalPowerSeriesCenteredAt.recovered_36 {a y z : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    (∫ x in y..z, (∑' n : ℕ, f.coeff n * (x - a) ^ n)) =
      ∑' n : ℕ,
        f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series
  | exact _root_.FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series (a := a) (y := y) (z := z) (f := f) (hRpos := hRpos) (hsub := hsub)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series <;> assumption
  | solve | symm; apply _root_.FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_36
end Section01
end Chap04



end Recovery_F_0f3c9872c41e5b766da4fe8d
