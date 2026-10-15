import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section02
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f6ab7697be3214514f8b5567



open scoped Topology

section Chap03
section Section02

/-  Definition 3.2: Pointwise convergence. A sequence of functions
`f` converges pointwise to `g` on `X` if for every `x`, the sequence
`n ↦ f n x` tends to `g x` (equivalently: for every `x` and `ε > 0` there
exists `N` such that for all `n ≥ N`, `dist (f n x) (g x) < ε`). -/

def recovered_0 {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ x : X, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (𝓝 (g x))

/-  Example 3.2.3: for any fixed `x ∈ ℝ`, the sequence `n ↦ x / n`
converges to `0` as `n → ∞`. -/

example : @recovered_0 = @_root_.PointwiseConvergent := rfl
#print axioms recovered_0

theorem recovered_1 (x : ℝ) :
    Filter.Tendsto (fun n : ℕ => x / (n : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
  first
  | exact _root_.tendsto_const_div_nat_atTop
  | solve | apply _root_.tendsto_const_div_nat_atTop <;> assumption

#print axioms recovered_1

lemma recovered_2
    {r : ℝ} (hr : 0 ≤ r) (h : r < 1) : |r| < 1 := by
  first
  | exact _root_.helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one
  | solve | apply _root_.helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one <;> assumption

#print axioms recovered_2

lemma recovered_3
    {r : ℝ} (hr : r ≤ 1) (h : ¬ r < 1) : r = 1 := by
  first
  | exact _root_.helperForExample_3_2_4_eq_one_of_le_one_of_not_lt_one
  | solve | apply _root_.helperForExample_3_2_4_eq_one_of_le_one_of_not_lt_one <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    PointwiseConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1) := by
  first
  | exact _root_.pointwiseConvergent_pow_on_unitInterval
  | solve | apply _root_.pointwiseConvergent_pow_on_unitInterval <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    (Filter.NeBot (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))) := by
  first
  | exact _root_.helperForExample_3_2_5_nhdsWithin_Ico_neBot
  | solve | apply _root_.helperForExample_3_2_5_nhdsWithin_Ico_neBot <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    (∀ n : ℕ,
      Filter.Tendsto (fun x : ℝ => x ^ n) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 (0 : ℝ))) ∧
    (Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (0 : ℝ))) ∧
    (¬ Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) := by
  first
  | exact _root_.pointwiseConvergence_not_preserve_limit_on_Ico
  | solve | apply _root_.pointwiseConvergence_not_preserve_limit_on_Ico <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)) then
    2 * (n + 1 : ℝ)
  else
    0

/-  Helper for Example 3.2.6: rewrite `spikeFunction` as an indicator of an interval. -/

example : @recovered_7 = @_root_.spikeFunction := rfl
#print axioms recovered_7

lemma recovered_8 (n : ℕ) :
    spikeFunction n =
      Set.indicator (Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)))
        (fun _ : ℝ => 2 * (n + 1 : ℝ)) := by
  first
  | exact _root_.helperForExample_3_2_6_spikeFunction_as_indicator
  | solve | apply _root_.helperForExample_3_2_6_spikeFunction_as_indicator <;> assumption

#print axioms recovered_8

lemma recovered_9 (n : ℕ) :
    (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) ∧
    1 / (2 * (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) ∧
    1 / (n + 1 : ℝ) ≤ (1 : ℝ) := by
  first
  | exact _root_.helperForExample_3_2_6_endpoints_properties
  | solve | apply _root_.helperForExample_3_2_6_endpoints_properties <;> assumption

#print axioms recovered_9

lemma recovered_10 (x : ℝ) :
    (∀ᶠ n in Filter.atTop, spikeFunction n x = 0) := by
  first
  | exact _root_.helperForExample_3_2_6_eventually_spikeFunction_eq_zero
  | solve | apply _root_.helperForExample_3_2_6_eventually_spikeFunction_eq_zero <;> assumption

#print axioms recovered_10

lemma recovered_11 (n : ℕ) :
    IntervalIntegrable (spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1 := by
  first
  | exact _root_.helperForExample_3_2_6_intervalIntegrable_spikeFunction
  | solve | apply _root_.helperForExample_3_2_6_intervalIntegrable_spikeFunction <;> assumption

#print axioms recovered_11

lemma recovered_12 (n : ℕ) :
    ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x = (1 : ℝ) := by
  first
  | exact _root_.helperForExample_3_2_6_intervalIntegral_spikeFunction
  | solve | apply _root_.helperForExample_3_2_6_intervalIntegral_spikeFunction <;> assumption

#print axioms recovered_12

theorem recovered_13 :
    PointwiseConvergent spikeFunction (fun _ : ℝ => 0) ∧
    (∀ n : ℕ,
      IntervalIntegrable (spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1) ∧
    (∀ n : ℕ, ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x = (1 : ℝ)) ∧
    (∫ x in (0 : ℝ)..(1 : ℝ), (0 : ℝ)) = (0 : ℝ) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(1 : ℝ), spikeFunction n x)
        Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ) := by
  first
  | exact _root_.counterexample_pointwiseIntegral_limit
  | solve | apply _root_.counterexample_pointwiseIntegral_limit <;> assumption

#print axioms recovered_13

noncomputable def recovered_14 (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (n : ℝ) (n + 1) then 1 else 0

/-  Helper for Example 3.2.7: `movingBump` is the indicator of `[n, n+1]`. -/

example : @recovered_14 = @_root_.movingBump := rfl
#print axioms recovered_14

lemma recovered_15 (n : ℕ) :
    movingBump n = (Set.Icc (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ) := by
  first
  | exact _root_.helperForExample_3_2_7_movingBump_eq_indicator
  | solve | apply _root_.helperForExample_3_2_7_movingBump_eq_indicator <;> assumption

#print axioms recovered_15

lemma recovered_16 (x : ℝ) :
    (fun n : ℕ => movingBump n x) =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)) := by
  first
  | exact _root_.helperForExample_3_2_7_eventually_movingBump_eq_zero
  | solve | apply _root_.helperForExample_3_2_7_eventually_movingBump_eq_zero <;> assumption

#print axioms recovered_16

lemma recovered_17 (n : ℕ) :
    MeasureTheory.volume.real (Set.Icc (n : ℝ) (n + 1)) = (1 : ℝ) := by
  first
  | exact _root_.helperForExample_3_2_7_volume_real_Icc_nat
  | solve | apply _root_.helperForExample_3_2_7_volume_real_Icc_nat <;> assumption

#print axioms recovered_17

lemma recovered_18 (n : ℕ) :
    (∫ x : ℝ, movingBump n x) = (1 : ℝ) := by
  first
  | exact _root_.helperForExample_3_2_7_integral_movingBump
  | solve | apply _root_.helperForExample_3_2_7_integral_movingBump <;> assumption

#print axioms recovered_18

theorem recovered_19 :
    PointwiseConvergent movingBump (fun _ : ℝ => 0) ∧
    (∀ n : ℕ, ∫ x, movingBump n x = (1 : ℝ)) ∧
    ((∫ x : ℝ, (0 : ℝ)) = (0 : ℝ)) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x, movingBump n x) Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ) := by
  first
  | exact _root_.movingBump_pointwiseIntegral_counterexample
  | solve | apply _root_.movingBump_pointwiseIntegral_counterexample <;> assumption

#print axioms recovered_19

theorem recovered_20 :
    PointwiseConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1) := by
  first
  | exact _root_.pointwiseConvergent_pow_on_Icc_zero_one
  | solve | apply _root_.pointwiseConvergent_pow_on_Icc_zero_one <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    (if (2 : ℝ) < 1 then (0 : ℝ) else 1) = 1 := by
  first
  | exact _root_.helperForExample_3_2_9_limitValue_at_two
  | solve | apply _root_.helperForExample_3_2_9_limitValue_at_two <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    ¬ Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)) Filter.atTop (𝓝 (1 : ℝ)) := by
  first
  | exact _root_.helperForExample_3_2_9_not_tendsto_pow_two_nhds_one
  | solve | apply _root_.helperForExample_3_2_9_not_tendsto_pow_two_nhds_one <;> assumption

#print axioms recovered_22

theorem recovered_23 :
    ¬ TendstoUniformly
        (fun n x => (x : ℝ) ^ n)
        (fun x => if (x : ℝ) < 1 then 0 else 1)
        Filter.atTop := by
  first
  | exact _root_.not_tendstoUniformly_pow_on_Icc_zero_one
  | solve | apply _root_.not_tendstoUniformly_pow_on_Icc_zero_one <;> assumption

#print axioms recovered_23

def recovered_24 {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  TendstoUniformly f g Filter.atTop

/-  Example 3.2.10: if a sequence of functions converges uniformly to `f` on `X`,
then it converges pointwise to `f` on `X`. -/

example : @recovered_24 = @_root_.UniformlyConvergent := rfl
#print axioms recovered_24

theorem recovered_25
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) :
    UniformlyConvergent f g → PointwiseConvergent f g := by
  first
  | exact _root_.uniformlyConvergent_implies_pointwiseConvergent
  | solve | apply _root_.uniformlyConvergent_implies_pointwiseConvergent <;> assumption

#print axioms recovered_25

lemma recovered_26
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : |(x : ℝ)| ≤ 1 := by
  first
  | exact _root_.helperForExample_3_2_11_abs_val_le_one
  | solve | apply _root_.helperForExample_3_2_11_abs_val_le_one <;> assumption

#print axioms recovered_26

lemma recovered_27
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) (n : ℕ) :
    dist (0 : ℝ) ((x : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  first
  | exact _root_.helperForExample_3_2_11_dist_zero_div_nat_le_one_div_nat
  | solve | apply _root_.helperForExample_3_2_11_dist_zero_div_nat_le_one_div_nat <;> assumption

#print axioms recovered_27

theorem recovered_28 :
    UniformlyConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) / (n : ℝ))
      (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.uniformlyConvergent_x_div_nat_on_Icc_zero_one
  | solve | apply _root_.uniformlyConvergent_x_div_nat_on_Icc_zero_one <;> assumption

#print axioms recovered_28

theorem recovered_29
    {X Y : Type*} [MetricSpace Y] (E : Set X)
    (f : ℕ → X → Y) (g : X → Y) :
    (PointwiseConvergent f g →
        PointwiseConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) ∧
      (UniformlyConvergent f g →
        UniformlyConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) := by
  first
  | exact _root_.convergence_restrict_subset
  | solve | apply _root_.convergence_restrict_subset <;> assumption

#print axioms recovered_29
end Section02
end Chap03



end Recovery_F_f6ab7697be3214514f8b5567
