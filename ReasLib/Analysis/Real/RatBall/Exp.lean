/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Analysis.Real.RatBall
public import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Glue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Rational enclosures for the exponential and smooth transition

The cutoff for the exponential series ensures that the omitted terms
decrease at least geometrically. The same remainder estimate handles
adaptive truncations. For the smooth transition the denominator has a
uniform lower bound, so the reciprocal enclosure is valid at every stage.
-/

@[expose] public section
open Filter
open scoped Topology
namespace RatBall

/-- Exponential Taylor sum with `n` terms. -/
def expSum (q : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, q^k / k.factorial

/-- Twice the first omitted absolute term. -/
def expError (q : ℚ) (n : ℕ) : ℚ := |q|^n / n.factorial * 2

theorem expError_nonneg (q : ℚ) (n : ℕ) : 0 ≤ expError q n := by unfold expError; positivity

theorem exp_error {q : ℚ} {n : ℕ} (h : |q|/(n+1) ≤ (1/2:ℚ)) :
    |Real.exp (q:ℝ)-(expSum q n:ℝ)| ≤ (expError q n:ℝ) := by
  have hh : ‖(q:ℂ)‖/(n+1:ℝ) ≤ 1/2 := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    have hh : ((|q|/(n+1):ℚ):ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr h
    simpa only [Rat.cast_div,Rat.cast_abs,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
      Rat.cast_ofNat] using hh
  have hc := Complex.exp_bound' (x := (q:ℂ)) (n := n) (by simpa using hh)
  have he : Complex.exp (q:ℂ)-(∑ k ∈ Finset.range n, (q:ℂ)^k/k.factorial) =
      Complex.ofReal (Real.exp (q:ℝ)-(expSum q n:ℝ)) := by
    simp [expSum,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_exp]
  rw [he,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_ratCast,Complex.norm_real,
    Real.norm_eq_abs] at hc
  simpa only [expError,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_abs,Rat.cast_natCast,
    Rat.cast_ofNat] using hc

/-- The first omitted term tends to zero even for varying arguments and precision. -/
theorem expError_tendsto {q : ℕ → ℚ} {x : ℝ} {κ : ℕ → ℕ}
    (hq : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x)) (hκ : Tendsto κ atTop atTop) :
    Tendsto (fun n => (expError (q n) (κ n) : ℝ)) atTop (𝓝 0) := by
  let C := |x| + 1
  have hb := hq.abs.eventually_lt_const (show |x| < C from lt_add_one _)
  have hf := (NormedSpace.expSeries_div_hasSum_exp C).summable.tendsto_atTop_zero.comp hκ
  refine squeeze_zero' (g := fun n => C ^ κ n / ((κ n).factorial : ℝ) * 2)
    (Eventually.of_forall (fun n => Rat.cast_nonneg.mpr (expError_nonneg _ _))) ?_
    (by simpa [Function.comp_def] using hf.mul_const 2)
  filter_upwards [hb] with n hn
  simp only [expError, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_abs,
    Rat.cast_natCast, Rat.cast_ofNat]
  gcongr

/-- A truncation length with successive ratios at most one half. -/
def expIndex (q : ℚ) (n : ℕ) : ℕ := n + ⌈2*|q|⌉₊ + 1

theorem expIndex_tendsto (q : ℚ) : Tendsto (expIndex q) atTop atTop := by
  exact tendsto_atTop_mono (fun n => by dsimp [expIndex]; omega) tendsto_id

/-- Compute a certified enclosure for the exponential. -/
def exp (q : ℚ) (k : ℕ) : RatBall :=
  let n := expIndex q k
  ⟨expSum q n, expError q n⟩

theorem exp_approximates (q : ℚ) : Approximates (exp q) (Real.exp q) := by
  refine ⟨fun k => exp_error (q := q) (n := expIndex q k) ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    unfold expIndex
    push_cast
    linarith [Nat.le_ceil (2 * |q|), Nat.cast_nonneg (α := ℚ) k]
  · exact expError_tendsto (q := fun _ => q) tendsto_const_nhds (expIndex_tendsto q)

/-- Enclose the smooth function `expNegInvGlue`. -/
def glue (q : ℚ) (n : ℕ) : RatBall :=
  if q ≤ 0 then point 0 else exp (-q⁻¹) n

theorem glue_approximates (q : ℚ) : Approximates (glue q) (expNegInvGlue q) := by
  unfold glue
  by_cases hq : q ≤ 0
  · have h : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    simpa [hq, expNegInvGlue.zero_of_nonpos h] using approximates_point 0
  · have h : ¬ (q : ℝ) ≤ 0 := by exact_mod_cast hq
    simpa [hq, expNegInvGlue, h] using exp_approximates (-q⁻¹)

/-- Enclose the monomials occurring in the derivatives of `expNegInvGlue`. -/
def invPowMul (m : ℕ) (q : ℚ) (n : ℕ) : RatBall :=
  (point (q⁻¹ ^ m)).mul (glue q n)

theorem invPowMul_approximates (m : ℕ) (q : ℚ) :
    Approximates (invPowMul m q) (expNegInvGlue.invPowMul m q) := by
  unfold invPowMul
  simpa only [Rat.cast_pow, Rat.cast_inv] using
    (approximates_point (q⁻¹ ^ m)).mul (glue_approximates q)

/-- Enclose the reciprocal of the smooth transition denominator. -/
def invDenom (q : ℚ) (n : ℕ) : RatBall :=
  ((glue q n).add (glue (1 - q) n)).invLower (1 / 9)

theorem invDenom_approximates (q : ℚ) :
    Approximates (invDenom q) (expNegInvGlue.denom q)⁻¹ := by
  have h := (glue_approximates q).add (glue_approximates (1 - q))
  simp only [Rat.cast_sub, Rat.cast_one] at h
  exact h.invLower (δ := 1 / 9) (by norm_num) (by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      expNegInvGlue.one_div_nine_le_denom (q : ℝ))

end RatBall
