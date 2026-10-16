import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap06.section02
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e237a7647cb2c52816bc8dba






section Chap06
section Section02

open Filter
open MeasureTheory
open BigOperators
open scoped Topology BigOperators

noncomputable section

/-  Example 6.2.1: For each `n`, define `fₙ : [0,1] → ℝ` by
`fₙ(x) = 1 - n x` when `x < 1 / n` and `fₙ(x) = 0` when `x ≥ 1 / n`.
Each `fₙ` is continuous, the pointwise limit is the function that is `1`
at `0` and `0` for `x > 0`, and this limit is not continuous at `0`. -/

def recovered_0 (n : ℕ) (x : ℝ) : ℝ :=
  if x < (1 : ℝ) / (Nat.succ n) then 1 - (Nat.succ n : ℝ) * x else 0

/-  The pointwise limit function in Example 6.2.1, equal to `1` at `0` and
`0` elsewhere. -/

example : @recovered_0 = @_root_.example6_2_1_fn := rfl
#print axioms recovered_0

def recovered_1 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

/-  The sequence `example6_2_1_fn n` consists of continuous functions. -/

example : @recovered_1 = @_root_.example6_2_1_limit := rfl
#print axioms recovered_1

lemma recovered_2 (n : ℕ) :
    Continuous fun x : ℝ => example6_2_1_fn n x := by
  first
  | exact _root_.example6_2_1_fn_continuous
  | solve | apply _root_.example6_2_1_fn_continuous <;> assumption

#print axioms recovered_2

lemma recovered_3 {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => example6_2_1_fn n x) atTop (𝓝 0) := by
  first
  | exact _root_.tendsto_example6_2_1_fn_of_pos
  | solve | apply _root_.tendsto_example6_2_1_fn_of_pos <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    Tendsto (fun n : ℕ => example6_2_1_fn n 0) atTop (𝓝 1) := by
  first
  | exact _root_.tendsto_example6_2_1_fn_zero
  | solve | apply _root_.tendsto_example6_2_1_fn_zero <;> assumption

#print axioms recovered_4

theorem recovered_5 :
    (Tendsto (fun n : ℕ => example6_2_1_fn n 0) atTop
        (𝓝 (example6_2_1_limit 0)))
    ∧ (∀ x > 0,
        Tendsto (fun n : ℕ => example6_2_1_fn n x) atTop
      (𝓝 (example6_2_1_limit x)))
    ∧ ¬ ContinuousAt example6_2_1_limit 0 := by
  first
  | exact _root_.example6_2_1_limit_not_continuous
  | solve | apply _root_.example6_2_1_limit_not_continuous <;> assumption

#print axioms recovered_5

theorem recovered_6 {S : Set ℝ} {f : S → ℝ} {fSeq : ℕ → S → ℝ}
    (hcont : ∀ n, Continuous (fSeq n))
    (hlim : TendstoUniformly fSeq f atTop) :
    Continuous f := by
  first
  | exact _root_.continuous_of_uniformLimit
  | solve | apply _root_.continuous_of_uniformLimit <;> assumption

#print axioms recovered_6

def recovered_7 (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0
  else
    if x < (1 : ℝ) / (Nat.succ n) then
      (Nat.succ n : ℝ) - (Nat.succ n : ℝ) ^ 2 * x
    else 0

/-  Each `example6_2_3_fn n` has integral `1/2` on the interval `(0, 1]`. -/

example : @recovered_7 = @_root_.example6_2_3_fn := rfl
#print axioms recovered_7

lemma recovered_8 (n : ℕ) :
    ∫ x in (0)..1, example6_2_3_fn n x = (1 : ℝ) / 2 := by
  first
  | exact _root_.example6_2_3_integral_half
  | solve | apply _root_.example6_2_3_integral_half <;> assumption

#print axioms recovered_8

lemma recovered_9 {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => example6_2_3_fn n x) atTop (𝓝 0) := by
  first
  | exact _root_.example6_2_3_pointwise_limit_zero
  | solve | apply _root_.example6_2_3_pointwise_limit_zero <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    Tendsto (fun n : ℕ => ∫ x in (0)..1, example6_2_3_fn n x)
      atTop (𝓝 ((1 : ℝ) / 2))
    ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => example6_2_3_fn n x) atTop (𝓝 0))
    ∧ ((1 : ℝ) / 2 ≠ (∫ _ in (0)..1, (0 : ℝ))) := by
  first
  | exact _root_.example6_2_3_integral_limit_ne_limit_integral
  | solve | apply _root_.example6_2_3_integral_limit_ne_limit_integral <;> assumption

#print axioms recovered_10

theorem recovered_11 {a b : ℝ}
    {f : ℝ → ℝ} {fSeq : ℕ → ℝ → ℝ}
    (hint : ∀ n, IntervalIntegrable (fSeq n) volume a b)
    (hlim : TendstoUniformlyOn fSeq f atTop (Set.Icc a b))
    (hab : a ≤ b) :
    IntervalIntegrable f volume a b
      ∧ Tendsto (fun n : ℕ => ∫ x in a..b, fSeq n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.integral_interval_tendsto_of_uniform_limit
  | solve | apply _root_.integral_interval_tendsto_of_uniform_limit <;> assumption

#print axioms recovered_11

lemma recovered_12 (n : ℕ) (x : ℝ) :
    |(((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
        (Nat.succ n : ℝ) - x)|
      ≤ 1 / (Nat.succ n : ℝ) := by
  first
  | exact _root_.example6_2_5_abs_diff_le
  | solve | apply _root_.example6_2_5_abs_diff_le <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    TendstoUniformlyOn
      (fun n : ℕ => fun x : ℝ =>
        ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
          (Nat.succ n : ℝ))
      (fun x : ℝ => x) atTop (Set.Icc (0 : ℝ) 1) := by
  first
  | exact _root_.example6_2_5_tendsto_uniformlyOn
  | solve | apply _root_.example6_2_5_tendsto_uniformlyOn <;> assumption

#print axioms recovered_13

lemma recovered_14 (n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ =>
        ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
          (Nat.succ n : ℝ))
      volume 0 1 := by
  first
  | exact _root_.example6_2_5_intervalIntegrable
  | solve | apply _root_.example6_2_5_intervalIntegrable <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    ∫ x in (0 : ℝ)..1, x = (1 : ℝ) / 2 := by
  first
  | exact _root_.example6_2_5_integral_id
  | solve | apply _root_.example6_2_5_integral_id <;> assumption

#print axioms recovered_15

theorem recovered_16 :
    Tendsto (fun n : ℕ =>
      ∫ x in (0)..1,
        ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2))
          / (Nat.succ n : ℝ))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
  first
  | exact _root_.example6_2_5_integral_limit
  | solve | apply _root_.example6_2_5_integral_limit <;> assumption

#print axioms recovered_16

def recovered_17 (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n then 1 else 0

/-  The pointwise limit in Example 6.2.6 is the Dirichlet function, equal to
`1` on rational points and `0` on irrational points. -/

example : @recovered_17 = @_root_.example6_2_6_fn := rfl
#print axioms recovered_17

def recovered_18 (x : ℝ) : ℝ := by
  classical
  exact if ∃ q : ℚ, (q : ℝ) = x then 1 else 0

/-  Each function in the sequence from Example 6.2.6 is Riemann integrable on
`[0, 1]` with integral `0`. -/

example : @recovered_18 = @_root_.example6_2_6_limit := rfl
#print axioms recovered_18

lemma recovered_19 (n : ℕ) :
    ∃ hf : RiemannIntegrableOn (example6_2_6_fn n) 0 1,
      riemannIntegral (example6_2_6_fn n) 0 1 hf = 0 := by
  first
  | exact _root_.example6_2_6_fn_riemann_integral
  | solve | apply _root_.example6_2_6_fn_riemann_integral <;> assumption

#print axioms recovered_19

lemma recovered_20 (x : ℝ) :
    Tendsto (fun n : ℕ => example6_2_6_fn n x) atTop (𝓝 (example6_2_6_limit x)) := by
  first
  | exact _root_.example6_2_6_tendsto_dirichlet
  | solve | apply _root_.example6_2_6_tendsto_dirichlet <;> assumption

#print axioms recovered_20

theorem recovered_21 :
    ¬ RiemannIntegrableOn example6_2_6_limit 0 1 := by
  first
  | exact _root_.example6_2_6_dirichlet_not_riemann_integrable
  | solve | apply _root_.example6_2_6_dirichlet_not_riemann_integrable <;> assumption

#print axioms recovered_21

def recovered_22 (n : ℕ) (x : ℝ) : ℝ :=
  if x < (1 : ℝ) / (Nat.succ n) then 0 else 1 / x

/-  The pointwise limit function in Example 6.2.7, equal to `0` at `0` and
`1 / x` for `x ≠ 0`. -/

example : @recovered_22 = @_root_.example6_2_7_fn := rfl
#print axioms recovered_22

def recovered_23 (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / x

/-  Each function from Example 6.2.7 is bounded on `[0, 1]` by `n + 1`. -/

example : @recovered_23 = @_root_.example6_2_7_limit := rfl
#print axioms recovered_23

lemma recovered_24 (n : ℕ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |example6_2_7_fn n x| ≤ (Nat.succ n : ℝ) := by
  first
  | exact _root_.example6_2_7_fn_bounded
  | solve | apply _root_.example6_2_7_fn_bounded <;> assumption

#print axioms recovered_24

lemma recovered_25 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => example6_2_7_fn n x) atTop (𝓝 (example6_2_7_limit x)) := by
  first
  | exact _root_.example6_2_7_tendsto
  | solve | apply _root_.example6_2_7_tendsto <;> assumption

#print axioms recovered_25

theorem recovered_26 :
    ¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |example6_2_7_limit x| ≤ C := by
  first
  | exact _root_.example6_2_7_limit_unbounded
  | solve | apply _root_.example6_2_7_limit_unbounded <;> assumption

#print axioms recovered_26

def recovered_27 (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((Nat.succ n : ℝ) * x) / (Nat.succ n : ℝ)


example : @recovered_27 = @_root_.example6_2_8_fn := rfl
#print axioms recovered_27

lemma recovered_28 (n : ℕ) (x : ℝ) :
    |example6_2_8_fn n x| ≤ 1 / (Nat.succ n : ℝ) := by
  first
  | exact _root_.example6_2_8_abs_le
  | solve | apply _root_.example6_2_8_abs_le <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    TendstoUniformly (fun n : ℕ => fun x : ℝ => example6_2_8_fn n x)
      (fun _ : ℝ => 0) atTop := by
  first
  | exact _root_.example6_2_8_uniform_tendsto_zero
  | solve | apply _root_.example6_2_8_uniform_tendsto_zero <;> assumption

#print axioms recovered_29

lemma recovered_30 (x : ℝ) :
    deriv (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  first
  | exact _root_.example6_2_8_deriv_limit
  | solve | apply _root_.example6_2_8_deriv_limit <;> assumption

#print axioms recovered_30

lemma recovered_31 (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => example6_2_8_fn n y) x =
      Real.cos ((Nat.succ n : ℝ) * x) := by
  first
  | exact _root_.example6_2_8_deriv
  | solve | apply _root_.example6_2_8_deriv <;> assumption

#print axioms recovered_31

lemma recovered_32 :
    ¬ Tendsto (fun n : ℕ => deriv (fun y : ℝ => example6_2_8_fn n y) Real.pi)
      atTop (𝓝 0) := by
  first
  | exact _root_.example6_2_8_deriv_not_tendsto_at_pi
  | solve | apply _root_.example6_2_8_deriv_not_tendsto_at_pi <;> assumption

#print axioms recovered_32

lemma recovered_33 :
    Tendsto (fun n : ℕ => deriv (fun y : ℝ => example6_2_8_fn n y) 0) atTop (𝓝 1) := by
  first
  | exact _root_.example6_2_8_deriv_at_zero
  | solve | apply _root_.example6_2_8_deriv_at_zero <;> assumption

#print axioms recovered_33

def recovered_34 (n : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + (Nat.succ n : ℝ) * x ^ 2)

/-  Pointwise limit function in Example 6.2.9, equal to `1` at `0` and `0`
elsewhere. -/

example : @recovered_34 = @_root_.example6_2_9_fn := rfl
#print axioms recovered_34

def recovered_35 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

/-  For `x ≠ 0`, `example6_2_9_fn n x` converges to `0` as `n → ∞`. -/

example : @recovered_35 = @_root_.example6_2_9_limit := rfl
#print axioms recovered_35

lemma recovered_36 {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => example6_2_9_fn n x) atTop (𝓝 0) := by
  first
  | exact _root_.example6_2_9_tendsto_of_ne_zero
  | solve | apply _root_.example6_2_9_tendsto_of_ne_zero <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    Tendsto (fun n : ℕ => example6_2_9_fn n 0) atTop (𝓝 1) := by
  first
  | exact _root_.example6_2_9_tendsto_zero
  | solve | apply _root_.example6_2_9_tendsto_zero <;> assumption

#print axioms recovered_37

theorem recovered_38 :
    ¬ ContinuousAt example6_2_9_limit 0 := by
  first
  | exact _root_.example6_2_9_limit_not_continuous
  | solve | apply _root_.example6_2_9_limit_not_continuous <;> assumption

#print axioms recovered_38

lemma recovered_39 (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => example6_2_9_fn n y) x =
      (-2 * (Nat.succ n : ℝ) * x) / (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
  first
  | exact _root_.example6_2_9_deriv
  | solve | apply _root_.example6_2_9_deriv <;> assumption

#print axioms recovered_39

lemma recovered_40 (x : ℝ) :
    Tendsto (fun n : ℕ => deriv (fun y : ℝ => example6_2_9_fn n y) x) atTop (𝓝 0) := by
  first
  | exact _root_.example6_2_9_deriv_tendsto_zero
  | solve | apply _root_.example6_2_9_deriv_tendsto_zero <;> assumption

#print axioms recovered_40

lemma recovered_41 :
    ¬ ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
        TendstoUniformlyOn (fun n : ℕ => fun x : ℝ => deriv (fun y : ℝ => example6_2_9_fn n y) x)
          (fun _ : ℝ => 0) atTop (Set.Icc a b) := by
  first
  | exact _root_.example6_2_9_deriv_not_uniform
  | solve | apply _root_.example6_2_9_deriv_not_uniform <;> assumption

#print axioms recovered_41

theorem recovered_42 :
    ¬ DifferentiableAt ℝ example6_2_9_limit 0 := by
  first
  | exact _root_.example6_2_9_limit_not_differentiable
  | solve | apply _root_.example6_2_9_limit_not_differentiable <;> assumption

#print axioms recovered_42

theorem recovered_43
    {a b : ℝ} (fSeq : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ)
    (hcont : ∀ n, ContDiffOn ℝ 1 (fSeq n) (Set.Icc a b))
    (hderiv : TendstoUniformlyOn
      (fun n x => derivWithin (fSeq n) (Set.Icc a b) x) g atTop (Set.Icc a b))
    (hc : c ∈ Set.Icc a b) (hval : ∃ l, Tendsto (fun n => fSeq n c) atTop (𝓝 l)) :
    ∃ f : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Set.Icc a b) ∧
        TendstoUniformlyOn fSeq f atTop (Set.Icc a b) ∧
          ∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x = g x := by
  first
  | exact _root_.uniform_limit_of_uniform_deriv
  | solve | apply _root_.uniform_limit_of_uniform_deriv <;> assumption

#print axioms recovered_43

theorem recovered_44 {a : ℝ} {c : ℕ → ℝ} {ρ r : ℝ}
    (hr : 0 < r) (hrρ : r < ρ)
    (hconv : ∀ x ∈ Set.Icc (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    TendstoUniformlyOn
      (fun N x => Finset.sum (Finset.range N) (fun n => c n * (x - a) ^ n))
      (fun x => tsum fun n => c n * (x - a) ^ n) atTop (Set.Icc (a - r) (a + r)) := by
  first
  | exact _root_.powerSeries_uniform_on_compact
  | solve | apply _root_.powerSeries_uniform_on_compact <;> assumption

#print axioms recovered_44

theorem recovered_45 {a : ℝ} {c : ℕ → ℝ} {ρ : ℝ}
    (hconv : ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    ContinuousOn (fun x => tsum fun n => c n * (x - a) ^ n) (Set.Ioo (a - ρ) (a + ρ)) := by
  first
  | exact _root_.powerSeries_sum_continuous
  | solve | apply _root_.powerSeries_sum_continuous <;> assumption

#print axioms recovered_45

@[simp] lemma recovered_46 (n : ℕ) : |(Nat.succ n : ℝ)| = (Nat.succ n : ℝ) := by
  first
  | exact _root_.abs_nat_succ_real
  | solve | apply _root_.abs_nat_succ_real <;> assumption

#print axioms recovered_46

theorem recovered_47 {a ρ : ℝ} {c : ℕ → ℝ}
    (hρ : 0 < ρ)
    (hconv : ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      (∫ t in a..x, tsum fun n => c n * (t - a) ^ n) =
        tsum fun n => (c n) / (Nat.succ n : ℝ) * (x - a) ^ (Nat.succ n) := by
  first
  | exact _root_.integral_powerSeries_eq_series
  | solve | apply _root_.integral_powerSeries_eq_series <;> assumption

#print axioms recovered_47

theorem recovered_48 {a ρ : ℝ} {c : ℕ → ℝ}
    (hconv : ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      Summable fun n => c n * (x - a) ^ n) :
    ∀ x ∈ Set.Ioo (a - ρ) (a + ρ),
      DifferentiableAt ℝ (fun y : ℝ => tsum fun n => c n * (y - a) ^ n) x ∧
        deriv (fun y : ℝ => tsum fun n => c n * (y - a) ^ n) x =
          (tsum fun n => (Nat.succ n : ℝ) * c (Nat.succ n) * (x - a) ^ n) ∧
        Summable fun n => (Nat.succ n : ℝ) * c (Nat.succ n) * (x - a) ^ n := by
  first
  | exact _root_.deriv_powerSeries_eq_series
  | solve | apply _root_.deriv_powerSeries_eq_series <;> assumption

#print axioms recovered_48

def recovered_49 (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (Nat.factorial n)


example : @recovered_49 = @_root_.example6_2_14_series := rfl
#print axioms recovered_49

lemma recovered_50 (x : ℝ) :
    Summable fun n : ℕ => x ^ n / (Nat.factorial n) := by
  first
  | exact _root_.example6_2_14_summable
  | solve | apply _root_.example6_2_14_summable <;> assumption

#print axioms recovered_50

@[simp] lemma recovered_51 : example6_2_14_series 0 = 1 := by
  first
  | exact _root_.example6_2_14_series_zero
  | solve | apply _root_.example6_2_14_series_zero <;> assumption

#print axioms recovered_51

lemma recovered_52 (x : ℝ) :
    HasDerivAt example6_2_14_series (example6_2_14_series x) x := by
  first
  | exact _root_.example6_2_14_deriv
  | solve | apply _root_.example6_2_14_deriv <;> assumption

#print axioms recovered_52

lemma recovered_53 (x : ℝ) :
    example6_2_14_series x = Real.exp x := by
  first
  | exact _root_.example6_2_14_series_eq_real_exp
  | solve | apply _root_.example6_2_14_series_eq_real_exp <;> assumption

#print axioms recovered_53

lemma recovered_54 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (∑' n : ℕ, (Nat.succ n : ℝ) * x ^ (Nat.succ n)) = x / (1 - x) ^ 2 := by
  first
  | exact _root_.example6_2_15_series_closed_form
  | solve | apply _root_.example6_2_15_series_closed_form <;> assumption

#print axioms recovered_54
end
end Section02
end Chap06



end Recovery_F_e237a7647cb2c52816bc8dba
