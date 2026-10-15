import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section01
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0f3c9872c41e5b766da4fe8d



section Chap04
section Section01

/-  Definition 4.1.1: For `a ∈ ℝ`, a formal power series centered at `a` is given by a sequence of real coefficients `(c_n)_{n≥0}`, corresponding to the formal expression `∑_{n=0}^∞ c_n (x - a)^n` in the indeterminate `x`; its `n`th coefficient is `coeff n`. -/


noncomputable def FormalPowerSeriesCenteredAt.recovered_1 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) : ENNReal :=
  (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius

/-  Helper for Theorem 4.1.1: `radiusOfConvergence` is the radius of the associated scalar formal multilinear series. -/

example : @FormalPowerSeriesCenteredAt.recovered_1 = @_root_.FormalPowerSeriesCenteredAt.radiusOfConvergence := rfl
#print axioms FormalPowerSeriesCenteredAt.recovered_1

lemma FormalPowerSeriesCenteredAt.recovered_2 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) :
    f.radiusOfConvergence = (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_2

noncomputable def recovered_3 (x : {x : ℝ // x ≠ 1}) : ℝ :=
  1 / (1 - (x : ℝ))

/-  Points of `(-1, 1)` are distinct from `1`. -/

example : @recovered_3 = @_root_.reciprocalOneSub := rfl
#print axioms recovered_3

lemma recovered_4 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : x ≠ 1 := by
  first
  | exact _root_.ne_one_of_mem_Ioo_neg_one_one
  | solve | apply _root_.ne_one_of_mem_Ioo_neg_one_one <;> assumption

#print axioms recovered_4

noncomputable def recovered_5 : ℝ → ℝ :=
  fun y => 1 / (1 - y)

/-  The total extension agrees with `reciprocalOneSub` away from `1`. -/

example : @recovered_5 = @_root_.reciprocalOneSub_ext := rfl
#print axioms recovered_5

lemma recovered_6 (x : ℝ) (hx : x ≠ 1) :
    reciprocalOneSub_ext x = reciprocalOneSub ⟨x, hx⟩ := by
  first
  | exact _root_.reciprocalOneSub_ext_eq
  | solve | apply _root_.reciprocalOneSub_ext_eq <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    (∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (-1 : ℝ) 1,
      (∑' n : ℕ, x ^ n) = 1 / (1 - x)
      ∧ 1 / (1 - x) = reciprocalOneSub_ext x)
    ∧ AnalyticAt ℝ reciprocalOneSub_ext 0 := by
  first
  | exact _root_.geometric_series_eq_reciprocalOneSub_and_analyticAt_zero
  | solve | apply _root_.geometric_series_eq_reciprocalOneSub_and_analyticAt_zero <;> assumption

#print axioms recovered_7

lemma recovered_8 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) : x ≠ 1 := by
  first
  | exact _root_.ne_one_of_mem_Ioo_one_three
  | solve | apply _root_.ne_one_of_mem_Ioo_one_three <;> assumption

#print axioms recovered_8

lemma recovered_9 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    |x - 2| < 1 := by
  first
  | exact _root_.helperForLemma_4_1_2_abs_shift_lt_one
  | solve | apply _root_.helperForLemma_4_1_2_abs_shift_lt_one <;> assumption

#print axioms recovered_9

lemma recovered_10 (x : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n = -((((-1 : ℝ) * (x - 2)) ^ n)) := by
  first
  | exact _root_.helperForLemma_4_1_2_alternating_term_as_neg_geometric
  | solve | apply _root_.helperForLemma_4_1_2_alternating_term_as_neg_geometric <;> assumption

#print axioms recovered_10

lemma recovered_11 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x) := by
  first
  | exact _root_.helperForLemma_4_1_2_tsum_identity
  | solve | apply _root_.helperForLemma_4_1_2_tsum_identity <;> assumption

#print axioms recovered_11

lemma recovered_12 : AnalyticAt ℝ reciprocalOneSub_ext 2 := by
  first
  | exact _root_.helperForLemma_4_1_2_analyticAt_two
  | solve | apply _root_.helperForLemma_4_1_2_analyticAt_two <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    (∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (1 : ℝ) 3,
      (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x)
      ∧ 1 / (1 - x) = reciprocalOneSub ⟨x, ne_one_of_mem_Ioo_one_three hx⟩)
    ∧ AnalyticAt ℝ reciprocalOneSub_ext 2 := by
  first
  | exact _root_.shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two
  | solve | apply _root_.shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two <;> assumption

#print axioms recovered_13

lemma FormalPowerSeriesCenteredAt.recovered_14
    {a : ℝ} (p : FormalMultilinearSeries ℝ ℝ ℝ) (hpos : 0 < p.radius) :
    HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_14

lemma FormalPowerSeriesCenteredAt.recovered_15
    {a r : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hrR : ENNReal.ofReal r < f.radiusOfConvergence) :
    ∃ ρ : NNReal, ENNReal.ofReal r < (ρ : ENNReal) ∧ (ρ : ENNReal) < f.radiusOfConvergence := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_15

lemma FormalPowerSeriesCenteredAt.recovered_16
    {a r ρ : ℝ} (hrρ : r < ρ) :
    Set.Icc (a - r) (a + r) ⊆ Metric.ball a ρ := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball <;> assumption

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
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_rewriteSeriesForms <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_17

lemma FormalPowerSeriesCenteredAt.recovered_18
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_18

lemma FormalPowerSeriesCenteredAt.recovered_19 {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) :
    f.radiusOfConvergence = (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_19

lemma FormalPowerSeriesCenteredAt.recovered_20
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    Filter.Tendsto (fun n : ℕ => ‖f.coeff n‖ * ‖x - a‖ ^ n) Filter.atTop (nhds 0) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_20

lemma FormalPowerSeriesCenteredAt.recovered_21
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    ENNReal.ofReal |x - a| ≤ f.radiusOfConvergence := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_21

theorem FormalPowerSeriesCenteredAt.recovered_22 {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : f.radiusOfConvergence < ENNReal.ofReal |x - a|) :
    ¬Summable (fun n : ℕ => f.coeff n * (x - a) ^ n) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.diverges_outside_radius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.diverges_outside_radius <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_22

theorem FormalPowerSeriesCenteredAt.recovered_23 {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    Summable (fun n : ℕ => |f.coeff n * (x - a) ^ n|) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius <;> assumption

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
  | solve | apply _root_.FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_24

lemma FormalPowerSeriesCenteredAt.recovered_25
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    Metric.eball a (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius =
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet <;> assumption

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
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_derivHasFPowerSeriesOnBall <;> assumption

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
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_rewriteDerivedPartialSums <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_27

lemma FormalPowerSeriesCenteredAt.recovered_28
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius <;> assumption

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
  | solve | apply _root_.FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_29

lemma FormalPowerSeriesCenteredAt.recovered_30
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    ENNReal.ofReal |y - a| < f.radiusOfConvergence
      ∧ ENNReal.ofReal |z - a| < f.radiusOfConvergence := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_30

lemma FormalPowerSeriesCenteredAt.recovered_31
    {a y z x : ℝ} (hx : x ∈ Set.uIcc y z) :
    |x - a| ≤ max |y - a| |z - a| := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_31

lemma FormalPowerSeriesCenteredAt.recovered_32
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) :
    Continuous (fun x : ℝ => f.coeff n * (x - a) ^ n) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_32

noncomputable def FormalPowerSeriesCenteredAt.recovered_33
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x => f.coeff n * (x - a) ^ n,
    FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous (a := a) f n⟩

/-  Helper for Theorem 4.1.5: the supremum norms of restricted terms on `Set.uIcc y z` form a summable series. -/

example : @FormalPowerSeriesCenteredAt.recovered_33 = @_root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap := rfl
#print axioms FormalPowerSeriesCenteredAt.recovered_33

lemma FormalPowerSeriesCenteredAt.recovered_34
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    Summable (fun n : ℕ =>
      ‖(FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap (a := a) f n).restrict
        (⟨Set.uIcc y z, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_34

lemma FormalPowerSeriesCenteredAt.recovered_35
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) :
    (∫ x in y..z, f.coeff n * (x - a) ^ n)
      = f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula
  | solve | apply _root_.FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula <;> assumption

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
  | solve | apply _root_.FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_36
end Section01
end Chap04



end Recovery_F_0f3c9872c41e5b766da4fe8d
