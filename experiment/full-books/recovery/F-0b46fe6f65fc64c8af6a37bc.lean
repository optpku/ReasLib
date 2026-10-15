import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section05
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0b46fe6f65fc64c8af6a37bc



open BigOperators
open scoped BigOperators Topology

section Chap02
section Section05

variable {α : Type*}

/-  Definition 2.5.1: For a sequence `x : ℕ → α`, the expression
`∑_{n=1}^{∞} x n` denotes the formal series. Its `k`-th partial sum is
`s k = ∑_{n=1}^k x n`. The series converges to `ℓ` when the partial sums
`s k` converge to `ℓ` as `k → ∞`; otherwise the series is divergent. When the
series converges we identify its value with this limit. -/

def recovered_0 [AddCommMonoid α] (x : ℕ → α) (k : ℕ) : α :=
  (Finset.Icc 1 k).sum fun n => x n


example : @recovered_0 = @_root_.partialSumsFromOne := rfl
#print axioms recovered_0

lemma recovered_1 {β : Type*} [AddCommMonoid β]
    (x : ℕ → β) (k : ℕ) :
    partialSumsFromOne x k =
      (Finset.range k).sum (fun n => x (n + 1)) := by
  first
  | exact _root_.partialSumsFromOne_eq_sum_range_succ
  | solve | apply _root_.partialSumsFromOne_eq_sum_range_succ <;> assumption

#print axioms recovered_1
variable [NormedAddCommGroup α]

/-  Convergence of the series `∑_{n=1}^{∞} x n` to a limit `ℓ`, expressed via
the convergence of the partial sums `∑_{n=1}^k x n` as `k → ∞`. -/

def recovered_2 (x : ℕ → α) (ℓ : α) : Prop :=
  HasSum (fun n => x (n + 1)) ℓ

/-  The series `∑_{n=1}^{∞} x n` is convergent if its partial sums admit some
limit. -/

example : @recovered_2 = @_root_.SeriesConvergesTo := rfl
#print axioms recovered_2

def recovered_3 (x : ℕ → α) : Prop :=
  Summable (fun n => x (n + 1))

/-  A divergent series is one whose partial sums do not converge. -/

example : @recovered_3 = @_root_.SeriesConvergent := rfl
#print axioms recovered_3

def recovered_4 (x : ℕ → α) : Prop :=
  ¬ SeriesConvergent x

/-  Definition 2.5.7: A series `∑_{n=1}^{∞} x n` is called Cauchy (a Cauchy
series) when its sequence of partial sums `∑_{n=1}^k x n` forms a Cauchy
sequence. -/

example : @recovered_4 = @_root_.SeriesDivergent := rfl
#print axioms recovered_4

def recovered_5 (x : ℕ → α) : Prop :=
  CauchySeq fun k : ℕ => partialSumsFromOne x k

/-  Bridge to mathlib's `HasSum`: using the shift starting at `1` our notion of
converging series agrees with `HasSum`. -/

example : @recovered_5 = @_root_.SeriesCauchy := rfl
#print axioms recovered_5

lemma recovered_6 (x : ℕ → α) (ℓ : α) :
    SeriesConvergesTo x ℓ ↔ HasSum (fun n => x (n + 1)) ℓ := by
  first
  | exact _root_.seriesConvergesTo_iff_hasSum_shift
  | solve | apply _root_.seriesConvergesTo_iff_hasSum_shift <;> assumption

#print axioms recovered_6

lemma recovered_7 (x : ℕ → α) :
    SeriesConvergent x ↔ Summable (fun n => x (n + 1)) := by
  first
  | exact _root_.seriesConvergent_iff_summable
  | solve | apply _root_.seriesConvergent_iff_summable <;> assumption

#print axioms recovered_7

lemma recovered_8 {x : ℕ → α} {ℓ : α} :
    SeriesConvergesTo x ℓ ↔
      Summable (fun n => x (n + 1)) ∧ tsum (fun n => x (n + 1)) = ℓ := by
  first
  | exact _root_.series_limit_eq_tsum
  | solve | apply _root_.series_limit_eq_tsum <;> assumption

#print axioms recovered_8

lemma recovered_9 (x : ℕ → α) (M : ℕ) :
    SeriesConvergent x ↔ SeriesConvergent (fun n => x (n + (M - 1))) := by
  first
  | exact _root_.series_convergent_iff_convergent_tail
  | solve | apply _root_.series_convergent_iff_convergent_tail <;> assumption

#print axioms recovered_9

lemma recovered_10 {r : ℝ} (h₁ : -1 < r) (h₂ : r < 1) :
    Summable (fun n : ℕ => r ^ n) ∧ tsum (fun n => r ^ n) = 1 / (1 - r) := by
  first
  | exact _root_.geometric_series_sum
  | solve | apply _root_.geometric_series_sum <;> assumption

#print axioms recovered_10

lemma recovered_11 (k : ℕ) :
    partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) k =
      1 - (1 / 2 : ℝ) ^ k := by
  first
  | exact _root_.geometric_half_partial_sum_closed_form
  | solve | apply _root_.geometric_half_partial_sum_closed_form <;> assumption

#print axioms recovered_11

lemma recovered_12 (k : ℕ) :
    partialSumsFromOne (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) k =
      1 - ((2 : ℝ) ^ k)⁻¹ := by
  first
  | exact _root_.geometric_half_partial_sum_closed_form_inv
  | solve | apply _root_.geometric_half_partial_sum_closed_form_inv <;> assumption

#print axioms recovered_12

lemma recovered_13 (k : ℕ) (hk : 1 ≤ k) :
    partialSumsFromOne (fun n : ℕ => (1 / 2 : ℝ) ^ n) k + (1 / 2 : ℝ) ^ k = 1 := by
  first
  | exact _root_.geometric_half_partial_sum_eq
  | solve | apply _root_.geometric_half_partial_sum_eq <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    SeriesConvergesTo (fun n : ℕ => (1 / 2 : ℝ) ^ n) (1 : ℝ) := by
  first
  | exact _root_.geometric_half_series_converges
  | solve | apply _root_.geometric_half_series_converges <;> assumption

#print axioms recovered_14

lemma recovered_15 {β : Type*} [AddCommMonoid β]
    (x : ℕ → β) {n k : ℕ} (hnk : n ≤ k) :
    partialSumsFromOne x k =
      partialSumsFromOne x n + (Finset.Icc (n + 1) k).sum (fun i => x i) := by
  first
  | exact _root_.partialSumsFromOne_add_tail
  | solve | apply _root_.partialSumsFromOne_add_tail <;> assumption

#print axioms recovered_15

lemma recovered_16 {β : Type*} [AddCommGroup β]
    (x : ℕ → β) {n k : ℕ} (hnk : n ≤ k) :
    partialSumsFromOne x k - partialSumsFromOne x n =
      (Finset.Icc (n + 1) k).sum (fun i => x i) := by
  first
  | exact _root_.partialSumsFromOne_sub_eq_tail
  | solve | apply _root_.partialSumsFromOne_sub_eq_tail <;> assumption

#print axioms recovered_16

lemma recovered_17 (x : ℕ → α) {n k : ℕ} (hnk : n ≤ k) :
    dist (partialSumsFromOne x n) (partialSumsFromOne x k) =
      ‖(Finset.Icc (n + 1) k).sum (fun i => x i)‖ := by
  first
  | exact _root_.dist_partialSums_eq_norm_tail
  | solve | apply _root_.dist_partialSums_eq_norm_tail <;> assumption

#print axioms recovered_17

lemma recovered_18 (x : ℕ → α) :
    SeriesCauchy x ↔
      ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → n < k →
        ‖(Finset.Icc (n + 1) k).sum (fun i => x i)‖ < ε := by
  first
  | exact _root_.series_cauchy_iff_tail_norm_small
  | solve | apply _root_.series_cauchy_iff_tail_norm_small <;> assumption

#print axioms recovered_18

lemma recovered_19 {x : ℕ → α} (hx : SeriesConvergent x) :
    Filter.Tendsto (fun n => x n) Filter.atTop (𝓝 (0 : α)) := by
  first
  | exact _root_.series_convergent_tendsto_zero
  | solve | apply _root_.series_convergent_tendsto_zero <;> assumption

#print axioms recovered_19

lemma recovered_20 {r : ℝ} (h : 1 ≤ |r|) : ¬ (‖r‖ < 1) := by
  first
  | exact _root_.abs_ge_one_not_norm_lt_one
  | solve | apply _root_.abs_ge_one_not_norm_lt_one <;> assumption

#print axioms recovered_20

lemma recovered_21 {r : ℝ} (h : 1 ≤ |r|) :
    ¬ Summable (fun n : ℕ => r ^ n) := by
  first
  | exact _root_.geometric_series_diverges_of_abs_ge_one
  | solve | apply _root_.geometric_series_diverges_of_abs_ge_one <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (↑n + 1 + 1)) := by
  first
  | exact _root_.harmonic_shift_not_summable
  | solve | apply _root_.harmonic_shift_not_summable <;> assumption

#print axioms recovered_22

lemma recovered_23 :
    SeriesDivergent (fun n : ℕ => (1 : ℝ) / (n + 1)) := by
  first
  | exact _root_.harmonic_series_diverges
  | solve | apply _root_.harmonic_series_diverges <;> assumption

#print axioms recovered_23

lemma recovered_24 {x : ℕ → ℝ} {α s : ℝ}
    (hx : SeriesConvergesTo x s) :
    SeriesConvergesTo (fun n => α * x n) (α * s) := by
  first
  | exact _root_.series_convergesTo_smul
  | solve | apply _root_.series_convergesTo_smul <;> assumption

#print axioms recovered_24

lemma recovered_25 {x y : ℕ → ℝ} {sx sy : ℝ}
    (hx : SeriesConvergesTo x sx) (hy : SeriesConvergesTo y sy) :
    SeriesConvergesTo (fun n => x n + y n) (sx + sy) := by
  first
  | exact _root_.series_convergesTo_add
  | solve | apply _root_.series_convergesTo_add <;> assumption

#print axioms recovered_25

lemma recovered_26 {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    SeriesConvergent x ↔
      BddAbove (Set.range fun k : ℕ => partialSumsFromOne x k) := by
  first
  | exact _root_.series_convergent_nonneg_iff_bddAbove
  | solve | apply _root_.series_convergent_nonneg_iff_bddAbove <;> assumption

#print axioms recovered_26

def recovered_27 (x : ℕ → α) : Prop :=
  SeriesConvergent (fun n => (‖x n‖ : ℝ))


example : @recovered_27 = @_root_.SeriesAbsolutelyConvergent := rfl
#print axioms recovered_27

def recovered_28 (x : ℕ → α) : Prop :=
  SeriesConvergent x ∧ ¬ SeriesAbsolutelyConvergent x

/-  Proposition 2.5.15: An absolutely convergent series `∑_{n=1}^{∞} x n`
necessarily converges. -/

example : @recovered_28 = @_root_.SeriesConditionallyConvergent := rfl
#print axioms recovered_28

lemma recovered_29 [CompleteSpace α] {x : ℕ → α}
    (h : SeriesAbsolutelyConvergent x) :
    SeriesConvergent x := by
  first
  | exact _root_.series_convergent_of_abs_convergent
  | solve | apply _root_.series_convergent_of_abs_convergent <;> assumption

#print axioms recovered_29

lemma recovered_30 {x y : ℕ → ℝ}
    (hxy : ∀ n, 0 ≤ x n ∧ x n ≤ y n) (hy : SeriesConvergent y) :
    SeriesConvergent x := by
  first
  | exact _root_.series_convergent_of_le
  | solve | apply _root_.series_convergent_of_le <;> assumption

#print axioms recovered_30

lemma recovered_31 {x y : ℕ → ℝ}
    (hxy : ∀ n, 0 ≤ x n ∧ x n ≤ y n) (hx : SeriesDivergent x) :
    SeriesDivergent y := by
  first
  | exact _root_.series_divergent_of_le
  | solve | apply _root_.series_divergent_of_le <;> assumption

#print axioms recovered_31

lemma recovered_32 (p : ℝ) :
    SeriesConvergent (fun n => 1 / (Nat.succ n : ℝ) ^ p) ↔ 1 < p := by
  first
  | exact _root_.p_series_converges_iff
  | solve | apply _root_.p_series_converges_iff <;> assumption

#print axioms recovered_32

lemma recovered_33 :
    SeriesConvergent (fun n : ℕ => 1 / ((n : ℝ) ^ 2 + 1)) := by
  first
  | exact _root_.series_convergent_one_div_sq_add_one
  | solve | apply _root_.series_convergent_one_div_sq_add_one <;> assumption

#print axioms recovered_33

lemma recovered_34 {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0) {L : ℝ}
    (hlim : Filter.Tendsto (fun n => |x (n + 1)| / |x n|) Filter.atTop (𝓝 L))
    (hL : L < 1) :
    SeriesAbsolutelyConvergent x := by
  first
  | exact _root_.ratio_test_converges
  | solve | apply _root_.ratio_test_converges <;> assumption

#print axioms recovered_34

lemma recovered_35 {x : ℕ → ℝ} (_hx : ∀ n, x n ≠ 0) {L : ℝ}
    (hlim : Filter.Tendsto (fun n => |x (n + 1)| / |x n|) Filter.atTop (𝓝 L))
    (hL : 1 < L) :
    SeriesDivergent x := by
  first
  | exact _root_.ratio_test_diverges
  | solve | apply _root_.ratio_test_diverges <;> assumption

#print axioms recovered_35

lemma recovered_36 :
    Summable (fun n : ℕ => (2 : ℝ) ^ n / Nat.factorial n) := by
  first
  | exact _root_.summable_pow_div_factorial
  | solve | apply _root_.summable_pow_div_factorial <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) / Nat.factorial (n + 1)) := by
  first
  | exact _root_.summable_shift_pow_div_factorial
  | solve | apply _root_.summable_shift_pow_div_factorial <;> assumption

#print axioms recovered_37

lemma recovered_38 :
    Summable (fun n : ℕ => ‖(2 : ℝ) ^ (n + 1) / Nat.factorial (n + 1)‖) := by
  first
  | exact _root_.summable_norm_shift_pow_div_factorial
  | solve | apply _root_.summable_norm_shift_pow_div_factorial <;> assumption

#print axioms recovered_38

lemma recovered_39 :
    SeriesAbsolutelyConvergent (fun n : ℕ => (2 : ℝ) ^ n / Nat.factorial n) := by
  first
  | exact _root_.series_abs_convergent_two_pow_div_factorial
  | solve | apply _root_.series_abs_convergent_two_pow_div_factorial <;> assumption

#print axioms recovered_39
end Section05
end Chap02



end Recovery_F_0b46fe6f65fc64c8af6a37bc
