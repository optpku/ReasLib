import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section05
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a38213f00c41b851f98928fc



section Chap03
section Section05

/-  Definition 3.8: (Finite sum of real-valued functions) Let (X,d_X) be a metric
space and let f^{(1)},...,f^{(N)} : X -> Real. The finite sum sum_{i=1}^N f^{(i)} :
X -> Real is defined by (sum_{i=1}^N f^{(i)})(x) = sum_{i=1}^N f^{(i)}(x). -/

def recovered_0 {X : Type*} {N : ℕ} (f : Fin N → X → Real) : X → Real :=
  fun x => Finset.univ.sum (fun i => f i x)

/-  The family of three functions `x`, `x^2`, and `x^3` indexed by `Fin 3`. -/

example : @recovered_0 = @_root_.finiteSumRealFunctions := rfl
#print axioms recovered_0

def recovered_1 : Fin 3 → ℝ → ℝ :=
  ![(fun x : ℝ => x), (fun x : ℝ => x ^ 2), (fun x : ℝ => x ^ 3)]

/-  Example 3.5.1: Let `f^{(1)}(x) = x`, `f^{(2)}(x) = x^2`, and `f^{(3)}(x) = x^3`.
Define `f := ∑_{i=1}^3 f^{(i)}`, so that `f(x) = x + x^2 + x^3`. -/

example : @recovered_1 = @_root_.example351_fi := rfl
#print axioms recovered_1

def recovered_2 : ℝ → ℝ :=
  finiteSumRealFunctions example351_fi

/-  The finite sum of `example351_fi` evaluates to `x + x^2 + x^3`. -/

example : @recovered_2 = @_root_.example351_f := rfl
#print axioms recovered_2

lemma recovered_3 (x : ℝ) :
    example351_f x = x + x ^ 2 + x ^ 3 := by
  first
  | exact _root_.example351_f_apply
  | solve | apply _root_.example351_f_apply <;> assumption

#print axioms recovered_3

lemma recovered_4
    {X Y : Type*} [Nonempty X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y)
    (hfb : ∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) :
    ∃ c : Fin n → Y, ∃ B : Fin n → ℝ, ∀ i x, dist (f i x) (c i) ≤ B i := by
  first
  | exact _root_.helperForText_3_5_2_chooseData
  | solve | apply _root_.helperForText_3_5_2_chooseData <;> assumption

#print axioms recovered_4

lemma recovered_5
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {f : Fin n → X → Y} {c : Fin n → Y} {B : Fin n → ℝ}
    {i : Fin n} {x : X} (h : dist (f i x) (c i) ≤ B i) :
    dist (f i x) (c i) ≤ max (B i) 0 := by
  first
  | exact _root_.helperForText_3_5_2_dist_le_maxBound
  | solve | apply _root_.helperForText_3_5_2_dist_le_maxBound <;> assumption

#print axioms recovered_5

lemma recovered_6
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (c : Fin n → Y) (x : X) :
    dist (Finset.univ.sum (fun i => f i x))
      (Finset.univ.sum (fun i => c i))
      ≤ Finset.univ.sum (fun i => dist (f i x) (c i)) := by
  first
  | exact _root_.helperForText_3_5_2_dist_sum_sum_le
  | solve | apply _root_.helperForText_3_5_2_dist_sum_sum_le <;> assumption

#print axioms recovered_6

lemma recovered_7
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (c : Fin n → Y) (B : Fin n → ℝ)
    (hcB : ∀ i x, dist (f i x) (c i) ≤ B i) (x : X) :
    Finset.univ.sum (fun i => dist (f i x) (c i))
      ≤ Finset.univ.sum (fun i => max (B i) 0) := by
  first
  | exact _root_.helperForText_3_5_2_sum_dist_le_sum_max
  | solve | apply _root_.helperForText_3_5_2_sum_dist_le_sum_max <;> assumption

#print axioms recovered_7

theorem recovered_8
    {X Y : Type*} [Nonempty X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y)
    (hfb : ∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) :
    ∃ y0 : Y, ∃ M : ℝ, ∀ x : X,
      dist (Finset.univ.sum (fun i => f i x)) y0 ≤ M := by
  first
  | exact _root_.finiteSum_boundedFunctions
  | solve | apply _root_.finiteSum_boundedFunctions <;> assumption

#print axioms recovered_8

theorem recovered_9
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (hfc : ∀ i, Continuous (f i)) :
    Continuous (fun x => Finset.univ.sum (fun i => f i x)) := by
  first
  | exact _root_.finiteSum_continuousFunctions
  | solve | apply _root_.finiteSum_continuousFunctions <;> assumption

#print axioms recovered_9


def recovered_11 {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) : X → ℝ :=
  fun x => (Finset.Icc 1 N).sum (fun n => f n x)

/-  Definition 3.9: [Infinite series of functions] Let `(X,d_X)` be a metric space and let
`(f^{(n)})_{n≥1}` be functions `f^{(n)} : X → ℝ`, with partial sums
`S_N(x) = ∑_{n=1}^N f^{(n)}(x)`. Let `f : X → ℝ`. (i) The series `∑_{n=1}^∞ f^{(n)}`
converges pointwise to `f` on `X` if for every `x ∈ X`, `lim_{N→∞} S_N(x) = f(x)`.
(ii) The series converges uniformly to `f` on `X` if `S_N → f` uniformly on `X`, i.e.
`lim_{N→∞} sup_{x∈X} |S_N(x) - f(x)| = 0`. -/

example : @recovered_11 = @_root_.seriesPartialSum := rfl
#print axioms recovered_11

def recovered_12 {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) (mode : SeriesConvergenceMode) : Prop :=
  match mode with
  | SeriesConvergenceMode.pointwise =>
      ∀ x, Filter.Tendsto (fun N => seriesPartialSum f N x) Filter.atTop (nhds (g x))
  | SeriesConvergenceMode.uniform =>
      TendstoUniformly (fun N => seriesPartialSum f N) g Filter.atTop

/-  A real-valued function on `X` is bounded if there exists `M ≥ 0` with `|f x| ≤ M` for all `x`. -/

example : @recovered_12 = @_root_.seriesConverges := rfl
#print axioms recovered_12

def recovered_13 {X : Type*} (f : X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M

/-  Definition 3.10: [Sup norm] Let `X` be a set and let `f : X → ℝ` be bounded.
The sup norm (uniform norm) is `‖f‖∞ = sup { |f(x)| : x ∈ X }`, and if `X = ∅`
then `‖f‖∞ = 0`. -/

example : @recovered_13 = @_root_.IsBoundedRealFunction := rfl
#print axioms recovered_13

noncomputable def recovered_14 {X : Type*} (f : {f : X → ℝ // IsBoundedRealFunction f}) : ℝ :=
  sSup (Set.range fun x => |f.1 x|)

/-  Helper for Text 3.5.4: bounded above range of absolute values. -/

example : @recovered_14 = @_root_.supNorm := rfl
#print axioms recovered_14

lemma recovered_15 {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) :
    BddAbove (Set.range (fun x : X => |f.1 x|)) := by
  first
  | exact _root_.helperForText_3_5_4_bddAbove_range_abs
  | solve | apply _root_.helperForText_3_5_4_bddAbove_range_abs <;> assumption

#print axioms recovered_15

lemma recovered_16 {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) (x : X) :
    |f.1 x| ≤ supNorm f := by
  first
  | exact _root_.helperForText_3_5_4_abs_le_supNorm
  | solve | apply _root_.helperForText_3_5_4_abs_le_supNorm <;> assumption

#print axioms recovered_16

theorem recovered_17 {X : Type*} [Nonempty X]
    (f : {f : X → ℝ // IsBoundedRealFunction f}) :
    0 ≤ supNorm f := by
  first
  | exact _root_.supNorm_nonneg
  | solve | apply _root_.supNorm_nonneg <;> assumption

#print axioms recovered_17

lemma recovered_18
    {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) (x : X) :
    seriesPartialSum f N x = (Finset.range N).sum (fun n => f (n + 1) x) := by
  first
  | exact _root_.helperForTheorem_3_5_seriesPartialSum_eq_sum_range_succ
  | solve | apply _root_.helperForTheorem_3_5_seriesPartialSum_eq_sum_range_succ <;> assumption

#print axioms recovered_18

lemma recovered_19
    {X : Type*} {f0 : X → ℝ} (hbf : IsBoundedRealFunction f0) (x : X) :
    ‖f0 x‖ ≤ supNorm ⟨f0, hbf⟩ := by
  first
  | exact _root_.helperForTheorem_3_5_norm_le_supNorm
  | solve | apply _root_.helperForTheorem_3_5_norm_le_supNorm <;> assumption

#print axioms recovered_19

lemma recovered_20
    {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hbounded : ∀ n, IsBoundedRealFunction (f n))
    (hsum : Summable (fun n => supNorm ⟨f n, hbounded n⟩)) :
    TendstoUniformly (fun N => seriesPartialSum f N)
      (fun x => ∑' n, f (n + 1) x) Filter.atTop := by
  first
  | exact _root_.helperForTheorem_3_5_tendstoUniformly_seriesPartialSum_tsum
  | solve | apply _root_.helperForTheorem_3_5_tendstoUniformly_seriesPartialSum_tsum <;> assumption

#print axioms recovered_20

lemma recovered_21
    {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (f n)) :
    ∀ N, Continuous (seriesPartialSum f N) := by
  first
  | exact _root_.helperForTheorem_3_5_seriesPartialSum_continuous
  | solve | apply _root_.helperForTheorem_3_5_seriesPartialSum_continuous <;> assumption

#print axioms recovered_21

theorem recovered_22 {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (f n))
    (hbounded : ∀ n, IsBoundedRealFunction (f n))
    (hsum : Summable (fun n => supNorm ⟨f n, hbounded n⟩)) :
    ∃ g : X → ℝ,
      seriesConverges f g SeriesConvergenceMode.uniform ∧
      Continuous g := by
  first
  | exact _root_.weierstrass_M_test
  | solve | apply _root_.weierstrass_M_test <;> assumption

#print axioms recovered_22

def recovered_23 (n : ℕ) (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) ^ n

/-  The geometric series sum function on `(-1,1)` given by `x ↦ x/(1-x)`. -/

example : @recovered_23 = @_root_.geometricSeriesTermOnIoo := rfl
#print axioms recovered_23

noncomputable def recovered_24 (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

/-  Helper for Example 3.5.2: closed form for the geometric series partial sum on `(-1,1)`. -/

example : @recovered_24 = @_root_.geometricSeriesSumOnIoo := rfl
#print axioms recovered_24

lemma recovered_25
    (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) (N : ℕ) :
    seriesPartialSum geometricSeriesTermOnIoo N x =
      ((x : ℝ) - (x : ℝ) ^ (N + 1)) / (1 - (x : ℝ)) := by
  first
  | exact _root_.helperForExample_3_5_2_seriesPartialSum_closedForm
  | solve | apply _root_.helperForExample_3_5_2_seriesPartialSum_closedForm <;> assumption

#print axioms recovered_25

lemma recovered_26
    (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) (N : ℕ) :
    dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x) =
      |(x : ℝ) ^ (N + 1) / (1 - (x : ℝ))| := by
  first
  | exact _root_.helperForExample_3_5_2_dist_to_limit_closedForm
  | solve | apply _root_.helperForExample_3_5_2_dist_to_limit_closedForm <;> assumption

#print axioms recovered_26

lemma recovered_27 :
    seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
      SeriesConvergenceMode.pointwise := by
  first
  | exact _root_.helperForExample_3_5_2_pointwiseConvergence
  | solve | apply _root_.helperForExample_3_5_2_pointwiseConvergence <;> assumption

#print axioms recovered_27

noncomputable def recovered_28 (N : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ (N + 1)

/-  Helper for Example 3.5.2: the point `x_N` is at least `1/2`. -/

example : @recovered_28 = @_root_.helperForExample_3_5_2_xNValue := rfl
#print axioms recovered_28

lemma recovered_29 (N : ℕ) :
    (1 / 2 : ℝ) ≤ helperForExample_3_5_2_xNValue N := by
  first
  | exact _root_.helperForExample_3_5_2_xN_ge_half
  | solve | apply _root_.helperForExample_3_5_2_xN_ge_half <;> assumption

#print axioms recovered_29

lemma recovered_30 (N : ℕ) :
    helperForExample_3_5_2_xNValue N ∈ Set.Ioo (-1) 1 := by
  first
  | exact _root_.helperForExample_3_5_2_xN_mem
  | solve | apply _root_.helperForExample_3_5_2_xN_mem <;> assumption

#print axioms recovered_30

lemma recovered_31 (N : ℕ) :
    ∃ x : {x : ℝ // x ∈ Set.Ioo (-1) 1},
      (1 / 2 : ℝ) ≤
        dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x) := by
  first
  | exact _root_.helperForExample_3_5_2_counterexample_large_error
  | solve | apply _root_.helperForExample_3_5_2_counterexample_large_error <;> assumption

#print axioms recovered_31

theorem recovered_32 :
    seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.pointwise ∧
      ¬ seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.uniform := by
  first
  | exact _root_.example352_pointwise_not_uniform
  | solve | apply _root_.example352_pointwise_not_uniform <;> assumption

#print axioms recovered_32

theorem recovered_33 {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) :
    seriesConverges f g SeriesConvergenceMode.uniform →
      seriesConverges f g SeriesConvergenceMode.pointwise := by
  first
  | exact _root_.seriesConverges_pointwise_of_uniform
  | solve | apply _root_.seriesConverges_pointwise_of_uniform <;> assumption

#print axioms recovered_33

def recovered_34 : Type := {x : ℝ // x ∈ Set.Ioo (-2 : ℝ) 1}

/-  The function `x ↦ 2x` on `(-2,1)`. -/

example : @recovered_34 = @_root_.example356_X := rfl
#print axioms recovered_34

def recovered_35 : example356_X → ℝ :=
  fun x => 2 * x.1

/-  The function `x ↦ 2x` on `(-2,1)` is bounded. -/

example : @recovered_35 = @_root_.example356_f := rfl
#print axioms recovered_35

lemma recovered_36 : IsBoundedRealFunction example356_f := by
  first
  | exact _root_.example356_f_bounded
  | solve | apply _root_.example356_f_bounded <;> assumption

#print axioms recovered_36

def recovered_37 : {f : example356_X → ℝ // IsBoundedRealFunction f} :=
  ⟨example356_f, example356_f_bounded⟩

/-  Pointwise bound for `|2x|` on `(-2,1)`. -/

example : @recovered_37 = @_root_.example356_f_boundedSubtype := rfl
#print axioms recovered_37

lemma recovered_38 (x : example356_X) :
    |example356_f x| ≤ 4 := by
  first
  | exact _root_.example356_abs_value_le_four
  | solve | apply _root_.example356_abs_value_le_four <;> assumption

#print axioms recovered_38

lemma recovered_39 (a : ℝ) (ha : a < 4) :
    let δ : ℝ := min ((4 - a) / 4) 1
    (-2 + δ) ∈ Set.Ioo (-2 : ℝ) 1 := by
  first
  | exact _root_.example356_delta_point_mem_Ioo
  | solve | apply _root_.example356_delta_point_mem_Ioo <;> assumption

#print axioms recovered_39

lemma recovered_40 (a : ℝ) (ha : a < 4) :
    ∃ x : example356_X, a < |example356_f x| := by
  first
  | exact _root_.example356_exists_abs_gt_of_lt_four
  | solve | apply _root_.example356_exists_abs_gt_of_lt_four <;> assumption

#print axioms recovered_40

lemma recovered_41 :
    supNorm example356_f_boundedSubtype ≤ 4 := by
  first
  | exact _root_.example356_supNorm_le_four
  | solve | apply _root_.example356_supNorm_le_four <;> assumption

#print axioms recovered_41

theorem recovered_42 :
    supNorm example356_f_boundedSubtype = 4 := by
  first
  | exact _root_.example356_supNorm_eq
  | solve | apply _root_.example356_supNorm_eq <;> assumption

#print axioms recovered_42

def recovered_43 (r : ℝ) (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) ^ n

/-  The geometric series sum function on `[-r,r]` given by `x ↦ x/(1-x)`. -/

example : @recovered_43 = @_root_.geometricSeriesTermOnIcc := rfl
#print axioms recovered_43

noncomputable def recovered_44 (r : ℝ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

/-  Helper for Example 3.5.8: bound `|x|` by `r` on `[-r,r]`. -/

example : @recovered_44 = @_root_.geometricSeriesSumOnIcc := rfl
#print axioms recovered_44

lemma recovered_45 {r : ℝ}
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) :
    |(x : ℝ)| ≤ r := by
  first
  | exact _root_.helperForExample_3_5_8_abs_coe_le_r
  | solve | apply _root_.helperForExample_3_5_8_abs_coe_le_r <;> assumption

#print axioms recovered_45

lemma recovered_46 {r : ℝ} (n : ℕ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) :
    |((x : ℝ) ^ n)| ≤ r ^ n := by
  first
  | exact _root_.helperForExample_3_5_8_abs_pow_le_r_pow
  | solve | apply _root_.helperForExample_3_5_8_abs_pow_le_r_pow <;> assumption

#print axioms recovered_46

lemma recovered_47 {r : ℝ} (hr0 : 0 < r)
    (n : ℕ) (h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n)) :
    supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n := by
  first
  | exact _root_.helperForExample_3_5_8_supNorm_term_eq_r_pow
  | solve | apply _root_.helperForExample_3_5_8_supNorm_term_eq_r_pow <;> assumption

#print axioms recovered_47

lemma recovered_48 {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, x ^ (n + 1)) = x / (1 - x) := by
  first
  | exact _root_.helperForExample_3_5_8_tsum_pow_succ_eq_div
  | solve | apply _root_.helperForExample_3_5_8_tsum_pow_succ_eq_div <;> assumption

#print axioms recovered_48

theorem recovered_49 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ n, Continuous (geometricSeriesTermOnIcc r n)) ∧
    (∀ n, IsBoundedRealFunction (geometricSeriesTermOnIcc r n)) ∧
    (∀ n, ∃ h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n),
      supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n) ∧
    seriesConverges (geometricSeriesTermOnIcc r) (geometricSeriesSumOnIcc r)
      SeriesConvergenceMode.uniform ∧
    Continuous (geometricSeriesSumOnIcc r) ∧
    (seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.pointwise ∧
      ¬ seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.uniform) := by
  first
  | exact _root_.example358_uniform_convergence_geometric_on_Icc
  | solve | apply _root_.example358_uniform_convergence_geometric_on_Icc <;> assumption

#print axioms recovered_49
end Section05
end Chap03



end Recovery_F_a38213f00c41b851f98928fc
