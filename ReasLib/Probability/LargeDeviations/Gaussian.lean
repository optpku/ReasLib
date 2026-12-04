/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Probability.Distributions.Gaussian
public import ReasLib.Probability.LargeDeviations.Basic
public import ReasLib.Probability.LargeDeviations.RateFunction
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.LiminfLimsup
import ReasLib.Analysis.Asymptotics.SmallNoiseExpGrowth
import ReasLib.Probability.Distributions.Gaussian.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large deviations for Gaussian laws and mixtures

At scale `ε log μ_ε`, a Gaussian with mean `m` and variance `ε` has quadratic
rate `(x - m) ^ 2 / 2`. If instead the standard deviation is `ε`, the same
logarithmic scale gives a rate that vanishes at zero and is infinite elsewhere
for the centered family. The module exhibits a strict upper bound for the first
centered family and a strict lower bound for the second.

The equal mixture of Gaussian laws with means `-1` and `1` and common variance `ε`
has rate given by the pointwise minimum of their quadratic rates. Its finite
sublevel sets are unions of the two corresponding closed intervals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

/-- The quadratic rate function `x ↦ x^2 / 2` valued in `ℝ≥0∞`. -/
@[expose] noncomputable def gaussianRate (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x ^ 2 / 2)

/-- The Gaussian quadratic rate function, coerced from `ℝ≥0∞` to `EReal`. -/
@[expose] noncomputable def gaussianRateEReal (x : ℝ) : EReal :=
  gaussianRate x

/-- The scaled logarithmic mass `ε log μ_ε(s)` of an event `s` under the centered Gaussian
law `μ_ε` with variance `ε` when `ε > 0`. -/
@[expose] noncomputable def gaussianSmallVarianceLogMass (s : Set ℝ) (ε : ℝ) : EReal :=
  (ε : EReal) * ENNReal.log (centeredGaussianReal ε s)

/-- Enlarging the underlying event can only increase the scaled
logarithmic mass when `ε > 0`. -/
private theorem gaussianSmallVarianceLogMass_mono {s t : Set ℝ} (hst : s ⊆ t)
    {ε : ℝ} (hε : 0 < ε) :
    gaussianSmallVarianceLogMass s ε ≤ gaussianSmallVarianceLogMass t ε := by
  -- Proof comment: monotonicity of the measure passes through `ENNReal.log`, and the positive
  -- prefactor `ε` preserves the order.
  rw [gaussianSmallVarianceLogMass, gaussianSmallVarianceLogMass]
  have hεE : 0 ≤ (ε : EReal) := by
    exact_mod_cast le_of_lt hε
  exact mul_le_mul_of_nonneg_left
    (ENNReal.log_le_log (measure_mono hst)) hεE

/-- Viewed in `EReal`, the Gaussian quadratic rate is the ordinary real
quadratic `x^2 / 2`. -/
theorem gaussianRateEReal_eq (x : ℝ) :
    gaussianRateEReal x = ((x ^ 2 / 2 : ℝ) : EReal) := by
  -- Proof comment: `x ^ 2 / 2` is nonnegative, so the `ENNReal.ofReal` coercion is the same as
  -- the direct real-to-`EReal` coercion.
  have hx : 0 ≤ x ^ 2 / 2 := by
    positivity
  rw [gaussianRateEReal, gaussianRate,
    ENNReal.ofReal_eq_coe_nnreal hx]
  rfl

/-- Every positive-variance scaled logarithmic mass is nonpositive
because a probability measure assigns mass at most `1` to every set. -/
private theorem gaussianSmallVarianceLogMass_nonpos {s : Set ℝ} {ε : ℝ} (hε : 0 < ε) :
    gaussianSmallVarianceLogMass s ε ≤ 0 := by
  -- Proof comment: `μ_ε s ≤ 1` gives `log μ_ε s ≤ 0`, and multiplying by the positive parameter
  -- keeps the inequality direction.
  rw [gaussianSmallVarianceLogMass]
  have hmass : centeredGaussianReal ε s ≤ 1 := by
    calc
      centeredGaussianReal ε s ≤ centeredGaussianReal ε Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := by
        simp [centeredGaussianReal]
  have hlog : ENNReal.log (centeredGaussianReal ε s) ≤ 0 := by
    simpa using
      (ENNReal.log_le_log hmass : ENNReal.log (centeredGaussianReal ε s) ≤
        ENNReal.log (1 : ENNReal))
  have hεE : 0 ≤ (ε : EReal) := by
    exact_mod_cast le_of_lt hε
  exact mul_nonpos_of_nonneg_of_nonpos hεE hlog

/-- The scaled logarithmic mass of the symmetric tail event is bounded
above by the quadratic rate `-r^2 / 2`, up to the vanishing prefactor `ε log 2`. -/
private theorem gaussianSmallVarianceLogMass_symmetricTail_le {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r) ε ≤
      ((ε * Real.log 2 - r ^ 2 / 2 : ℝ) : EReal) := by
  let tail : Set ℝ := Set.Iic (-r) ∪ Set.Ici r
  let bound : ℝ := 2 * Real.exp (-(r ^ 2) / (2 * ε))
  have hBoundReal :
      (centeredGaussianReal ε).real tail ≤ bound := by
    -- Proof comment: use the already established real-valued Chernoff estimate for the symmetric
    -- Gaussian tail.
    simpa [centeredGaussianReal, tail, bound] using gaussianReal_symmetricTail_real_le hr hε
  have hBoundNonneg : 0 ≤ bound := by
    dsimp [bound]
    positivity
  have hBoundPos : 0 < bound := by
    dsimp [bound]
    positivity
  have hMeasureNeTop : centeredGaussianReal ε tail ≠ ∞ := by
    rw [centeredGaussianReal]
    exact measure_ne_top _ _
  have hMassENN :
      centeredGaussianReal ε tail ≤ ENNReal.ofReal bound := by
    -- Proof comment: convert the real-valued tail estimate back to the original `ENNReal` mass.
    refine (ENNReal.le_ofReal_iff_toReal_le hMeasureNeTop hBoundNonneg).2 ?_
    exact hBoundReal
  have hεE : 0 ≤ (ε : EReal) := by
    exact_mod_cast le_of_lt hε
  calc
    gaussianSmallVarianceLogMass tail ε =
        (ε : EReal) * ENNReal.log (centeredGaussianReal ε tail) := by
      rw [gaussianSmallVarianceLogMass]
    _ ≤ (ε : EReal) * ENNReal.log (ENNReal.ofReal bound) := by
      exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hMassENN) hεE
    _ = ((ε * Real.log bound : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal_of_pos hBoundPos, ← EReal.coe_mul]
    _ = ((ε * Real.log 2 - r ^ 2 / 2 : ℝ) : EReal) := by
      -- Proof comment: split the logarithm into the constant `log 2` part and the optimized
      -- Gaussian exponent, then simplify the linear term in `ε`.
      congr 1
      dsimp [bound]
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      field_simp [hε.ne']
      ring

/-- The limsup of the symmetric tail logarithmic mass is bounded by
`-r^2 / 2`. -/
private theorem gaussianSmallVarianceLogMass_symmetricTail_limsup_le {r : ℝ}
    (hr : 0 < r) :
    Filter.limsup (gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r))
        (𝓝[>] (0 : ℝ)) ≤
      -((((r ^ 2) / 2 : ℝ) : EReal)) := by
  let upperApprox : ℝ → EReal := fun ε ↦ ((ε * Real.log 2 - r ^ 2 / 2 : ℝ) : EReal)
  have hEventually :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r) ε ≤ upperApprox ε := by
    -- Proof comment: the pointwise tail estimate already holds for every sufficiently small
    -- positive variance parameter.
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := by
      simpa using hε
    simpa [upperApprox] using gaussianSmallVarianceLogMass_symmetricTail_le hr hεpos
  have hUpperApproxTendstoReal :
      Tendsto (fun ε : ℝ ↦ ε * Real.log 2 - r ^ 2 / 2) (𝓝[>] (0 : ℝ))
        (𝓝 (-(r ^ 2 / 2 : ℝ))) := by
    -- Proof comment: the error term `ε log 2` vanishes at `0`, so the real-valued approximation
    -- converges to the quadratic tail rate.
    have hCont : Continuous fun ε : ℝ ↦ ε * Real.log 2 - r ^ 2 / 2 := by
      fun_prop
    have hCont0 : ContinuousAt (fun ε : ℝ ↦ ε * Real.log 2 - r ^ 2 / 2) 0 :=
      hCont.continuousAt
    simpa using hCont0.continuousWithinAt.tendsto
  have hUpperApproxTendsto :
      Tendsto upperApprox (𝓝[>] (0 : ℝ)) (𝓝 (-((((r ^ 2) / 2 : ℝ) : EReal)))) := by
    -- Proof comment: the eventual upper approximation stays in the finite real part of `EReal`,
    -- so the ordinary real limit transports directly.
    simpa [upperApprox] using (EReal.tendsto_coe.2 hUpperApproxTendstoReal)
  calc
    Filter.limsup (gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r))
        (𝓝[>] (0 : ℝ)) ≤
      Filter.limsup upperApprox (𝓝[>] (0 : ℝ)) :=
      limsup_le_limsup hEventually
    _ = -((((r ^ 2) / 2 : ℝ) : EReal)) :=
      hUpperApproxTendsto.limsup_eq

/-- The finite sublevel sets of `x ↦ x^2 / 2` are exactly symmetric
compact intervals. -/
theorem gaussianRate_sublevel_eq_Icc (a : ℝ≥0) :
    gaussianRate ⁻¹' Set.Iic (a : ℝ≥0∞) =
      Set.Icc (-Real.sqrt (2 * a)) (Real.sqrt (2 * a)) := by
  ext x
  constructor
  · intro hx
    -- Convert the `ℝ≥0∞` bound back to an ordinary real quadratic inequality.
    have hx' : x ^ 2 / 2 ≤ (a : ℝ) := by
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hx
    have hsq : x ^ 2 ≤ 2 * (a : ℝ) := by
      nlinarith
    -- The quadratic bound forces `x` into the corresponding interval.
    exact ⟨Real.neg_sqrt_le_of_sq_le hsq, Real.le_sqrt_of_sq_le hsq⟩
  · rintro ⟨hxlo, hxhi⟩
    -- The interval description gives a uniform quadratic upper bound.
    have hsq : x ^ 2 ≤ 2 * (a : ℝ) := by
      exact (Real.sq_le (by positivity)).2 ⟨hxlo, hxhi⟩
    have hx' : x ^ 2 / 2 ≤ (a : ℝ) := by
      nlinarith
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).2 hx'

/-- The quadratic map `I(x) = x^2 / 2`, viewed as an `ℝ≥0∞`-valued map, is a
good rate function on `ℝ`: it is lower semicontinuous and every finite sublevel set is compact. -/
instance instIsGoodGaussianRate :
    IsGoodRateFunction gaussianRate := by
  refine ⟨?_, ?_⟩
  · -- The rate function is continuous, hence lower semicontinuous.
    have hcont : Continuous gaussianRate := by
      exact ENNReal.continuous_ofReal.comp ((continuous_id.pow 2).div_const (2 : ℝ))
    exact hcont.lowerSemicontinuous
  · intro a
    -- Rewrite the sublevel set as a compact interval.
    rw [gaussianRate_sublevel_eq_Icc]
    exact isCompact_Icc

/-- The explicit interval mass lower bound turns into a corresponding
lower bound for the scaled logarithmic exponent. -/
private theorem gaussianSmallVarianceLogMass_Icc_lowerApprox {x δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ((ε * Real.log (2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹) -
        (|x| + δ) ^ 2 / 2 : ℝ) : EReal) ≤
      gaussianSmallVarianceLogMass (Set.Icc (x - δ) (x + δ)) ε := by
  -- Proof comment: transport the explicit interval mass floor through `ENNReal.log` exactly once,
  -- then simplify the logarithm of the Gaussian lower bound.
  let bound : ℝ :=
    2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((|x| + δ) ^ 2) / (2 * ε))
  have hMassENN :
      ENNReal.ofReal bound ≤ centeredGaussianReal ε (Set.Icc (x - δ) (x + δ)) := by
    simpa [bound] using centeredGaussianReal_Icc_lowerBound (x := x) hδ hε
  have hBoundPos : 0 < bound := by
    dsimp [bound]
    positivity
  have hPrefactorPos : 0 < 2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
    positivity
  have hεE : 0 ≤ (ε : EReal) := by
    exact_mod_cast le_of_lt hε
  calc
    ((ε * Real.log (2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹) -
        (|x| + δ) ^ 2 / 2 : ℝ) : EReal)
        = ((ε * Real.log bound : ℝ) : EReal) := by
          -- Proof comment: split the logarithm of the lower bound into the prefactor term and the
          -- Gaussian exponential term, then simplify the resulting linear expression in `ε`.
          congr 1
          dsimp [bound]
          rw [Real.log_mul hPrefactorPos.ne' (Real.exp_pos _).ne', Real.log_exp]
          field_simp [hε.ne']
          ring
    _ = (ε : EReal) * ENNReal.log (ENNReal.ofReal bound) := by
          rw [ENNReal.log_ofReal_of_pos hBoundPos, ← EReal.coe_mul]
    _ ≤ (ε : EReal) * ENNReal.log
          (centeredGaussianReal ε (Set.Icc (x - δ) (x + δ))) := by
          exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hMassENN) hεE
    _ = gaussianSmallVarianceLogMass (Set.Icc (x - δ) (x + δ)) ε := by
          rw [gaussianSmallVarianceLogMass]

/-- The interval lower approximation converges to the quadratic rate
`-((|x| + δ)^2 / 2)` as `ε ↓ 0`. -/
private theorem gaussianSmallVarianceLogMass_Icc_le_liminf {x δ : ℝ} (hδ : 0 < δ) :
    -((((|x| + δ) ^ 2) / 2 : ℝ) : EReal) ≤
      Filter.liminf (gaussianSmallVarianceLogMass (Set.Icc (x - δ) (x + δ)))
        (𝓝[>] (0 : ℝ)) := by
  -- Proof comment: compare the interval exponent with its explicit lower approximation, then show
  -- that the lower approximation converges to the quadratic rate because the `ε` and `ε log ε`
  -- error terms vanish at `0`.
  let lowerApprox : ℝ → EReal := fun ε ↦
    ((ε * Real.log (2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹) -
        (|x| + δ) ^ 2 / 2 : ℝ) : EReal)
  have hEventuallyCompare :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        lowerApprox ε ≤
          gaussianSmallVarianceLogMass (Set.Icc (x - δ) (x + δ)) ε := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simpa [lowerApprox] using gaussianSmallVarianceLogMass_Icc_lowerApprox (x := x) hδ hε
  have hRewriteEventually :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε * Real.log (2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹) - (|x| + δ) ^ 2 / 2 =
          ε * (Real.log (2 * δ) - Real.log (2 * Real.pi) / 2) -
            (1 / 2 : ℝ) * (Real.log ε * ε) - (|x| + δ) ^ 2 / 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hTwoDeltaNe : 2 * δ ≠ 0 := by
      positivity
    have hTwoPiNe : 2 * Real.pi ≠ 0 := by
      positivity
    have hTwoPiPos : 0 < 2 * Real.pi * ε := by
      have hTwoPiPos' : 0 < 2 * Real.pi := by positivity
      simpa [mul_assoc, mul_left_comm, mul_comm] using mul_pos hTwoPiPos' hε
    rw [Real.log_mul hTwoDeltaNe]
    · rw [Real.log_inv, Real.log_sqrt hTwoPiPos.le, Real.log_mul hTwoPiNe hε.ne']
      ring
    · positivity
  have hConstTendsto :
      Tendsto
        (fun ε : ℝ ↦ ε * (Real.log (2 * δ) - Real.log (2 * Real.pi) / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hCont :
        Continuous (fun ε : ℝ ↦ ε * (Real.log (2 * δ) - Real.log (2 * Real.pi) / 2)) := by
      fun_prop
    have hCont0 :
        ContinuousAt (fun ε : ℝ ↦ ε * (Real.log (2 * δ) - Real.log (2 * Real.pi) / 2)) 0 :=
      hCont.continuousAt
    simpa using hCont0.continuousWithinAt.tendsto
  have hLogTendsto :
      Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * (Real.log ε * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hLogCore :
        Tendsto (fun ε : ℝ ↦ Real.log ε * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.rpow_one, mul_comm] using
        (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2))).mul
        hLogCore)
  have hApproxReal :
      Tendsto
        (fun ε : ℝ ↦ ε * Real.log (2 * δ * (Real.sqrt (2 * Real.pi * ε))⁻¹) -
          (|x| + δ) ^ 2 / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-((|x| + δ) ^ 2 / 2 : ℝ))) := by
    have hMain :
        Tendsto
          (fun ε : ℝ ↦
            ε * (Real.log (2 * δ) - Real.log (2 * Real.pi) / 2) -
              (1 / 2 : ℝ) * (Real.log ε * ε) - (|x| + δ) ^ 2 / 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (-((|x| + δ) ^ 2 / 2 : ℝ))) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        ((hConstTendsto.sub hLogTendsto).sub_const ((|x| + δ) ^ 2 / 2))
    exact Filter.Tendsto.congr' (hRewriteEventually.mono fun _ hEq ↦ hEq.symm) hMain
  have hApproxTendsto :
      Tendsto lowerApprox (𝓝[>] (0 : ℝ))
        (𝓝 (-((((|x| + δ) ^ 2) / 2 : ℝ) : EReal))) := by
    simpa [lowerApprox] using (EReal.tendsto_coe.2 hApproxReal)
  calc
    -((((|x| + δ) ^ 2) / 2 : ℝ) : EReal) =
        Filter.liminf lowerApprox (𝓝[>] (0 : ℝ)) := hApproxTendsto.liminf_eq.symm
    _ ≤ Filter.liminf (gaussianSmallVarianceLogMass (Set.Icc (x - δ) (x + δ)))
          (𝓝[>] (0 : ℝ)) :=
        liminf_le_liminf hEventuallyCompare

/-- A closed set in `ℝ` missing `0` stays a positive distance away
from the origin. -/
private theorem exists_pos_le_abs_of_isClosed_of_zero_not_mem {F : Set ℝ} (hF : IsClosed F)
    (h0 : (0 : ℝ) ∉ F) :
    ∃ r > 0, ∀ x ∈ F, r ≤ |x| := by
  have hnhds : Fᶜ ∈ 𝓝 (0 : ℝ) := hF.isOpen_compl.mem_nhds (by simpa using h0)
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨r, hrpos, hrsub⟩
  refine ⟨r, hrpos, ?_⟩
  intro x hx
  -- Proof comment: any point of `F` cannot lie in the open ball around `0` that avoids `F`,
  -- so its absolute value is at least the chosen radius.
  by_contra hxlt
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hxlt
  exact (hrsub hxball) hx

/-- Any strict upper-bound test value above
`-sInf (gaussianRateEReal '' F)` can be converted into a symmetric tail cutoff
for the closed set `F`. -/
private theorem exists_symmetricTailSubset_of_lt_rateInf_closed {F : Set ℝ} {y : ℝ}
    (hF : IsClosed F) (hFne : F.Nonempty) (h0 : (0 : ℝ) ∉ F)
    (hy : ((y : EReal)) > -sInf (gaussianRateEReal '' F)) :
    ∃ r > 0, F ⊆ Set.Iic (-r) ∪ Set.Ici r ∧ -((((r ^ 2) / 2 : ℝ) : EReal)) < (y : EReal) := by
  by_cases hyPos : 0 < y
  · rcases exists_pos_le_abs_of_isClosed_of_zero_not_mem hF h0 with ⟨r, hr, hrabs⟩
    refine ⟨r, hr, ?_, ?_⟩
    · intro x hx
      have hxabs : r ≤ |x| := hrabs x hx
      -- Proof comment: a lower bound on `|x|` rules out the open interval `(-r, r)`, hence `x`
      -- lies in one of the two closed tails.
      by_cases hxle : x ≤ -r
      · exact Or.inl hxle
      · have hxr : r ≤ x := by
          by_contra hxr
          have hxIoo : x ∈ Set.Ioo (-r) r := by
            exact ⟨lt_of_not_ge hxle, lt_of_not_ge hxr⟩
          have hlt : |x| < r := by
            exact (abs_lt.2 hxIoo)
          exact (not_lt_of_ge hxabs) hlt
        exact Or.inr hxr
    · -- Proof comment: when `y` is already positive, any symmetric tail cutoff gives a negative
      -- exponent, hence it is automatically strictly below `y`.
      have hnonneg : 0 ≤ ((r ^ 2) / 2 : ℝ) := by positivity
      have hltReal : -((r ^ 2) / 2 : ℝ) < y := by
        nlinarith
      have hltE : (((-((r ^ 2) / 2 : ℝ)) : ℝ) : EReal) < (y : EReal) := by
        exact_mod_cast hltReal
      simpa using hltE
  · have hyInf : (((-y : ℝ)) : EReal) < sInf (gaussianRateEReal '' F) := by
      simpa using EReal.neg_strictAnti hy
    rcases hFne with ⟨x₀, hx₀⟩
    rcases exists_between hyInf with ⟨z, hyz, hzInf⟩
    have hzTop : z ≠ ⊤ := by
      exact ne_top_of_lt (lt_of_lt_of_le hzInf (sInf_le ⟨x₀, hx₀, rfl⟩))
    have hzBot : z ≠ ⊥ := ne_bot_of_gt hyz
    let a : ℝ := z.toReal
    have haEq : ((a : ℝ) : EReal) = z := by
      simpa [a] using EReal.coe_toReal hzTop hzBot
    have haPos : 0 < a := by
      have hnonneg : 0 ≤ -y := by
        nlinarith [le_of_not_gt hyPos]
      have hlt : (0 : EReal) < (a : ℝ) := by
        rw [haEq]
        exact lt_of_le_of_lt (by exact_mod_cast hnonneg) hyz
      exact_mod_cast hlt
    let r : ℝ := Real.sqrt (2 * a)
    have hrPos : 0 < r := by
      dsimp [r]
      apply Real.sqrt_pos.2
      positivity
    refine ⟨r, hrPos, ?_, ?_⟩
    · intro x hx
      have haxE : ((a : ℝ) : EReal) < gaussianRateEReal x := by
        rw [haEq]
        exact lt_of_lt_of_le hzInf (sInf_le ⟨x, hx, rfl⟩)
      have hax : a < x ^ 2 / 2 := by
        rw [gaussianRateEReal_eq x] at haxE
        exact_mod_cast haxE
      have hrSq : r ^ 2 = 2 * a := by
        dsimp [r]
        rw [Real.sq_sqrt]
        positivity
      have hsq : r ^ 2 < |x| ^ 2 := by
        have : r ^ 2 < x ^ 2 := by
          nlinarith [hax, hrSq]
        simpa [sq_abs] using this
      have hxabs : r < |x| := by
        nlinarith [hsq, hrPos, abs_nonneg x]
      -- Proof comment: the strict quadratic lower bound forces `|x|` past the cutoff radius, so
      -- `x` belongs to one of the two closed tails.
      by_cases hxle : x ≤ -r
      · exact Or.inl hxle
      · have hxr : r ≤ x := by
          by_contra hxr
          have hxIoo : x ∈ Set.Ioo (-r) r := by
            exact ⟨lt_of_not_ge hxle, lt_of_not_ge hxr⟩
          have hlt : |x| < r := by
            exact (abs_lt.2 hxIoo)
          exact (not_le_of_gt hxabs) hlt.le
        exact Or.inr hxr
    · -- Proof comment: the extra gap `a > -y` turns the quadratic tail rate at `r` into a strict
      -- inequality below the test value `y`.
      have hay : -y < a := by
        rw [← haEq] at hyz
        exact_mod_cast hyz
      have hrSq : r ^ 2 = 2 * a := by
        dsimp [r]
        rw [Real.sq_sqrt]
        positivity
      have hltReal : -((r ^ 2) / 2 : ℝ) < y := by
        nlinarith
      exact_mod_cast hltReal

/-- For every open set `G ⊆ ℝ`, the centered Gaussian family
`μ_ε = N(0, ε)` satisfies the LDP lower bound with rate function `I(x) = x^2 / 2`. -/
theorem gaussian_ldp_lowerBound :
    ∀ G : Set ℝ, IsOpen G →
      -sInf (gaussianRateEReal '' G) ≤
        Filter.liminf (gaussianSmallVarianceLogMass G) (𝓝[>] (0 : ℝ)) := by
  intro G hG
  by_cases hEmpty : G = ∅
  · simp [hEmpty]
  have hGne : G.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
  rw [Filter.le_liminf_iff']
  intro y hy
  by_cases hyBot : y = ⊥
  · -- Proof comment: the bottom comparison value is eventually below every exponent term.
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp [hyBot]
  have hyTop : y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hy le_top)
  let yr : ℝ := y.toReal
  have hyr : ((yr : ℝ) : EReal) = y := by
    simpa [yr] using EReal.coe_toReal hyTop hyBot
  have hyInf : sInf (gaussianRateEReal '' G) < -y := by
    simpa using EReal.neg_strictAnti hy
  obtain ⟨z, hzInf, hzy⟩ := exists_between hyInf
  obtain ⟨w, hwImage, hwz⟩ :=
    exists_lt_of_csInf_lt (s := gaussianRateEReal '' G)
      (show (gaussianRateEReal '' G).Nonempty from
        hGne.image gaussianRateEReal)
      hzInf
  rcases hwImage with ⟨x, hxG, rfl⟩
  have hyRate : y < -gaussianRateEReal x := by
    have hyzNeg : y < -z := by
      simpa using EReal.neg_strictAnti hzy
    have hzwNeg : -z < -gaussianRateEReal x := by
      simpa using EReal.neg_strictAnti hwz
    exact hyzNeg.trans hzwNeg
  have hyRateReal : yr < -(x ^ 2 / 2 : ℝ) := by
    have hyRateE :
        ((yr : ℝ) : EReal) < -(((x ^ 2 / 2 : ℝ) : EReal)) := by
      rw [hyr]
      simpa [gaussianRateEReal_eq x] using hyRate
    exact_mod_cast hyRateE
  rcases Metric.isOpen_iff.mp hG x hxG with ⟨r, hrPos, hrSub⟩
  let rateAround : ℝ → ℝ := fun d ↦ -(((|x| + d) ^ 2) / 2)
  have hRateCont : Continuous rateAround := by
    fun_prop
  have hRateAtZero : yr < rateAround 0 := by
    simpa [rateAround, sq_abs] using hyRateReal
  have hRateOpen : IsOpen (rateAround ⁻¹' Set.Ioi yr) := by
    exact isOpen_Ioi.preimage hRateCont
  have hRateZeroMem : (0 : ℝ) ∈ rateAround ⁻¹' Set.Ioi yr := by
    simpa [rateAround] using hRateAtZero
  rcases Metric.isOpen_iff.mp hRateOpen 0 hRateZeroMem with ⟨ρ, hρPos, hρSub⟩
  let d : ℝ := min (r / 2) (ρ / 2)
  have hdPos : 0 < d := by
    have hrHalfPos : 0 < r / 2 := by
      positivity
    have hRhoHalfPos : 0 < ρ / 2 := by
      positivity
    dsimp [d]
    exact lt_min hrHalfPos hRhoHalfPos
  have hdLtR : d < r := by
    have hdLe : d ≤ r / 2 := by
      dsimp [d]
      exact min_le_left _ _
    nlinarith
  have hdLtRho : d < ρ := by
    have hdLe : d ≤ ρ / 2 := by
      dsimp [d]
      exact min_le_right _ _
    nlinarith
  have hRateAtDReal : yr < rateAround d := by
    have hBall0 : d ∈ Metric.ball (0 : ℝ) ρ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hdPos.le] using hdLtRho
    exact hρSub hBall0
  have hRateAtD :
      y < -((((|x| + d) ^ 2) / 2 : ℝ) : EReal) := by
    rw [← hyr]
    dsimp [rateAround] at hRateAtDReal
    exact_mod_cast hRateAtDReal
  have hIccSubset : Set.Icc (x - d) (x + d) ⊆ G := by
    -- Proof comment: every point of the chosen interval stays inside the open ball furnished by
    -- openness of `G`, so the whole interval lies in `G`.
    intro t ht
    have hAbs : |t - x| ≤ d := by
      refine abs_le.2 ?_
      constructor <;> linarith [ht.1, ht.2]
    have hBall : t ∈ Metric.ball x r := by
      simpa [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt hAbs hdLtR
    exact hrSub hBall
  have hIntervalLiminf :
      y < Filter.liminf
        (gaussianSmallVarianceLogMass (Set.Icc (x - d) (x + d)))
        (𝓝[>] (0 : ℝ)) := by
    exact lt_of_lt_of_le hRateAtD
      (gaussianSmallVarianceLogMass_Icc_le_liminf (x := x) (δ := d) hdPos)
  have hEventuallyInterval :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        y < gaussianSmallVarianceLogMass (Set.Icc (x - d) (x + d)) ε := by
    exact eventually_lt_of_lt_liminf hIntervalLiminf
  have hEventuallyMono :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        gaussianSmallVarianceLogMass (Set.Icc (x - d) (x + d)) ε ≤
          gaussianSmallVarianceLogMass G ε := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact gaussianSmallVarianceLogMass_mono hIccSubset hε
  filter_upwards [hEventuallyInterval, hEventuallyMono] with ε hyε hMono
  exact hyε.le.trans hMono

/-- For every closed set `F ⊆ ℝ`, the centered Gaussian family
`μ_ε = N(0, ε)` satisfies the LDP upper bound with rate function `I(x) = x^2 / 2`. -/
theorem gaussian_ldp_upperBound :
    ∀ F : Set ℝ, IsClosed F →
      Filter.limsup (gaussianSmallVarianceLogMass F) (𝓝[>] (0 : ℝ)) ≤
        -sInf (gaussianRateEReal '' F) := by
  intro F hF
  by_cases hEmpty : F = ∅
  · have hEventually :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          gaussianSmallVarianceLogMass (∅ : Set ℝ) ε = ⊥ := by
      -- Proof comment: the empty set has Gaussian mass `0`, hence its scaled logarithmic mass is
      -- eventually `-∞`.
      filter_upwards [eventually_mem_nhdsWithin] with ε hε
      have hεE : 0 < (ε : EReal) := by
        exact_mod_cast hε
      have hEmptyExp :
          gaussianSmallVarianceLogMass (∅ : Set ℝ) ε = (ε : EReal) * ⊥ := by
        rw [gaussianSmallVarianceLogMass]
        simp [centeredGaussianReal]
      rw [hEmptyExp]
      simpa using EReal.mul_bot_of_pos hεE
    have hEmptyLimsup :
        Filter.limsup (gaussianSmallVarianceLogMass (∅ : Set ℝ)) (𝓝[>] (0 : ℝ)) ≤
          -sInf (gaussianRateEReal '' (∅ : Set ℝ)) := by
      rw [Filter.limsup_congr hEventually]
      simp
    simpa [hEmpty] using hEmptyLimsup
  by_cases h0 : (0 : ℝ) ∈ F
  · have hEventually :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), gaussianSmallVarianceLogMass F ε ≤ 0 := by
      -- Proof comment: every event has probability at most `1`, so the scaled log-masses are
      -- eventually nonpositive.
      filter_upwards [eventually_mem_nhdsWithin] with ε hε
      exact gaussianSmallVarianceLogMass_nonpos hε
    have hLimsupNonpos :
        Filter.limsup (gaussianSmallVarianceLogMass F) (𝓝[>] (0 : ℝ)) ≤ 0 :=
      limsup_le_of_le
        (hf := by
          simpa [Filter.IsCoboundedUnder] using
            (Filter.isCobounded_le_of_bot :
              (Filter.map (gaussianSmallVarianceLogMass F) (𝓝[>] (0 : ℝ))).IsCobounded
                (· ≤ ·)))
        hEventually
    have hZeroMem : (0 : EReal) ∈ gaussianRateEReal '' F := by
      refine ⟨0, h0, ?_⟩
      simp [gaussianRateEReal, gaussianRate]
    have hRateNonneg :
        ∀ z ∈ gaussianRateEReal '' F, (0 : EReal) ≤ z := by
      rintro z ⟨x, hx, rfl⟩
      rw [gaussianRateEReal_eq x]
      positivity
    have hsInfEq : sInf (gaussianRateEReal '' F) = (0 : EReal) := by
      refine le_antisymm (sInf_le hZeroMem) (le_sInf hRateNonneg)
    simpa [hsInfEq] using hLimsupNonpos
  have hFne : F.Nonempty := by
    by_contra hFne
    exact hEmpty (Set.not_nonempty_iff_eq_empty.mp hFne)
  rw [Filter.limsup_le_iff']
  intro y hy
  by_cases hyTop : y = ⊤
  · simp [hyTop]
  obtain ⟨z, hzLeft, hzRight⟩ := exists_between hy
  have hzBot : z ≠ ⊥ := ne_bot_of_gt hzLeft
  have hzTop : z ≠ ⊤ := ne_top_of_lt (hzRight.trans_le le_top)
  let yz : ℝ := z.toReal
  have hyz : ((yz : ℝ) : EReal) > -sInf (gaussianRateEReal '' F) := by
    -- Proof comment: choose a finite real test value strictly between the target upper bound and
    -- the ambient comparison point `y`.
    rw [EReal.coe_toReal hzTop hzBot]
    exact hzLeft
  rcases exists_symmetricTailSubset_of_lt_rateInf_closed hF hFne h0 hyz with
    ⟨r, hr, hSubset, hTailRateLt⟩
  have hMonoEventually :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        gaussianSmallVarianceLogMass F ε ≤
          gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r) ε := by
    -- Proof comment: once the closed set is contained in the symmetric tail event, monotonicity
    -- transfers the tail estimate to `F`.
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact gaussianSmallVarianceLogMass_mono hSubset hε
  have hTailEventually :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r) ε < z := by
    have hTailLimsupLt :
        Filter.limsup
            (gaussianSmallVarianceLogMass (Set.Iic (-r) ∪ Set.Ici r))
            (𝓝[>] (0 : ℝ)) < z := by
      -- Proof comment: the symmetric-tail limsup is already strictly below the chosen comparison
      -- point by the cutoff lemma.
      rw [← EReal.coe_toReal hzTop hzBot]
      exact (gaussianSmallVarianceLogMass_symmetricTail_limsup_le hr).trans_lt hTailRateLt
    exact eventually_lt_of_limsup_lt hTailLimsupLt
  filter_upwards [hMonoEventually, hTailEventually] with ε hεMono hεTail
  exact hεMono.trans (hεTail.le.trans hzRight.le)

/-- The closed set `{0}` gives a strict instance of the LDP upper bound for
`μ_ε = N(0, ε)`, so equality need not hold in (LDP 2). -/
theorem gaussian_ldp_upperBound_strictAtZero :
    Filter.limsup (gaussianSmallVarianceLogMass ({0} : Set ℝ)) (𝓝[>] (0 : ℝ)) <
      -sInf (gaussianRateEReal '' ({0} : Set ℝ)) := by
  have hEventually :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), gaussianSmallVarianceLogMass ({0} : Set ℝ) ε = ⊥ := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hExp :
        gaussianSmallVarianceLogMass ({0} : Set ℝ) ε =
          (ε : EReal) * ⊥ := by
      -- The singleton mass vanishes for every positive variance.
      rw [gaussianSmallVarianceLogMass, centeredGaussianReal_apply_singleton_zero hε,
        ENNReal.log_zero]
    have hεE : 0 < (ε : EReal) := by
      exact_mod_cast hε
    -- Multiplying a positive coefficient by `⊥` keeps the exponent at `⊥`.
    rw [hExp]
    simpa using EReal.mul_bot_of_pos hεE
  have hRateImage :
      gaussianRateEReal '' ({0} : Set ℝ) = ({0} : Set EReal) := by
    -- The rate function takes the value `0` at the unique point of the singleton.
    ext y
    simp [gaussianRateEReal, gaussianRate]
  -- Compare `-∞` on the left with the exact rate value `0` on the right.
  have hLimsupEq :
      Filter.limsup (gaussianSmallVarianceLogMass ({0} : Set ℝ)) (𝓝[>] (0 : ℝ)) = ⊥ := by
    rw [Filter.limsup_congr hEventually, Filter.limsup_const_bot]
  rw [hLimsupEq, hRateImage, sInf_singleton, neg_zero]
  simp

/-- The centered Gaussian probability family `μ_ε = 𝒩(0, ε²)` for positive standard deviations `ε`. -/
@[expose] noncomputable def gaussianStddevFamily : PositiveProbabilityFamily ℝ :=
  fun ε ↦
    ⟨gaussianReal 0 ⟨(ε : ℝ) ^ 2, sq_nonneg (ε : ℝ)⟩, inferInstance⟩

/-- Evaluating `gaussianStddevFamily` at `ε` gives the centered Gaussian law with variance
`ε²`. -/
theorem gaussianStddevFamily_apply (ε : PositiveParameter) :
    (gaussianStddevFamily ε : Measure ℝ) =
      gaussianReal 0 ⟨(ε : ℝ) ^ 2, sq_nonneg (ε : ℝ)⟩ := by
  -- The family was defined by this exact Gaussian formula.
  rfl

/-- The rate function for concentration at zero, equal to `0` at the origin and `∞` away from `0`. -/
@[expose] noncomputable def zeroDiracRate (x : ℝ) : ℝ≥0∞ :=
  if x = 0 then 0 else ⊤

/-- Away from the origin, `zeroDiracRate` is infinite. -/
theorem zeroDiracRate_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    zeroDiracRate x = ⊤ := by
  -- Unfold the definition and take the nonzero branch of the `if`.
  simp [zeroDiracRate, hx]

/-- Every `μ_ε` assigns mass `1 / 2` to the positive half-line. -/
private theorem gaussianStddevFamily_positiveHalfline_mass (ε : PositiveParameter) :
    (gaussianStddevFamily ε : Measure ℝ) (Set.Ioi (0 : ℝ)) = (1 / 2 : ℝ≥0∞) := by
  rw [gaussianStddevFamily_apply]
  let v : ℝ≥0 := ⟨(ε : ℝ) ^ 2, sq_nonneg (ε : ℝ)⟩
  have hv : v ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 (ne_of_gt ε.2)) (congrArg Subtype.val h)
  have hsum := prob_add_prob_compl (μ := gaussianReal 0 v)
    (measurableSet_Iic (a := (0 : ℝ)))
  rw [gaussianReal_Iic_mean hv, Set.compl_Iic] at hsum
  calc
    gaussianReal 0 v (Set.Ioi 0) = 1 - (1 / 2 : ℝ≥0∞) := by
      exact ENNReal.eq_sub_of_add_eq (by simp) (by simpa [add_comm] using hsum)
    _ = 1 / 2 := by norm_num

/-- Outside a fixed ball, `μ_ε` is bounded by an explicit Gaussian tail
estimate at variance `ε²`. -/
private theorem gaussianStddevFamily_tailMass_complBall_le {r : ℝ} (hr : 0 < r)
    {ε : PositiveParameter} (_hεr : (ε : ℝ) ≤ r) :
    (gaussianStddevFamily ε : Measure ℝ) ((Metric.ball 0 r)ᶜ) ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * (ε : ℝ) ^ 2))) := by
  have hTailSet : ((Metric.ball 0 r)ᶜ : Set ℝ) = Set.Iic (-r) ∪ Set.Ici r := by
    -- Proof comment: for a ball centered at `0`, being outside the ball is the same as lying in
    -- one of the two closed tails.
    ext x
    constructor
    · intro hx
      by_cases hxle : x ≤ -r
      · exact Or.inl hxle
      · have hxr : r ≤ x := by
          by_contra hxr
          exact hx <| by
            simpa [Metric.mem_ball, abs_lt] using ⟨lt_of_not_ge hxle, lt_of_not_ge hxr⟩
        exact Or.inr hxr
    · rintro (hx | hx) hball
      · have hballConj : -r < x ∧ x < r := by
          simpa [Metric.mem_ball, abs_lt] using hball
        have hlt : -r < x := hballConj.1
        exact (not_lt_of_ge hx) hlt
      · have hballConj : -r < x ∧ x < r := by
          simpa [Metric.mem_ball, abs_lt] using hball
        have hlt : x < r := hballConj.2
        exact (not_lt_of_ge hx) hlt
  rw [hTailSet, gaussianStddevFamily_apply]
  have hvar : 0 < (ε : ℝ) ^ 2 := pow_pos ε.2 2
  have hvariance : Real.toNNReal ((ε : ℝ) ^ 2) =
      (⟨(ε : ℝ) ^ 2, sq_nonneg (ε : ℝ)⟩ : ℝ≥0) :=
    NNReal.eq (Real.coe_toNNReal _ hvar.le)
  rw [← hvariance]
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_
  exact gaussianReal_symmetricTail_real_le hr hvar

/-- The explicit tail estimate turns into a logarithmic upper bound on
the scaled mass outside a fixed ball. -/
private theorem gaussianStddevFamily_scaledLogMass_tail_le {r : ℝ}
    (hr : 0 < r) {ε : PositiveParameter} (hεr : (ε : ℝ) ≤ r) :
    scaledLogMassAlong
        (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id ((Metric.ball 0 r)ᶜ) ε ≤
      (((((ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ))) : ℝ)) : EReal) := by
  let bound : ℝ := 2 * Real.exp (-(r ^ 2) / (2 * (ε : ℝ) ^ 2))
  have hMassENN :
      (gaussianStddevFamily ε : Measure ℝ) ((Metric.ball 0 r)ᶜ) ≤ ENNReal.ofReal bound := by
    simpa [bound] using gaussianStddevFamily_tailMass_complBall_le hr (ε := ε) hεr
  have hBoundPos : 0 < bound := by
    dsimp [bound]
    positivity
  have hεE : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  calc
    scaledLogMassAlong
        (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id ((Metric.ball 0 r)ᶜ) ε =
          ((ε : ℝ) : EReal) *
            ENNReal.log ((gaussianStddevFamily ε : Measure ℝ) ((Metric.ball 0 r)ᶜ)) := by
      rfl
    _ ≤ ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal bound) := by
      exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hMassENN) hεE
    _ = (((ε : ℝ) * Real.log bound : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal_of_pos hBoundPos, ← EReal.coe_mul]
    _ = (((((ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ))) : ℝ)) : EReal) := by
      -- Proof comment: split the logarithm into the constant `log 2` term and the Gaussian
      -- exponent, then simplify the prefactor algebra.
      have hεpos : 0 < (ε : ℝ) := ε.2
      have hεne : (ε : ℝ) ≠ 0 := ne_of_gt hεpos
      congr 1
      dsimp [bound]
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      field_simp [hεne]
      ring_nf

/-- If a probability measure puts less than `1 / 2` mass on the
complement of a measurable set, then the set itself carries at least `1 / 2` mass. -/
private theorem one_half_le_measure_of_compl_lt_half
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} (hs : MeasurableSet s)
    (hcompl : μ sᶜ < (1 / 2 : ℝ≥0∞)) :
    (1 / 2 : ℝ≥0∞) ≤ μ s := by
  have hsum : μ s + μ sᶜ = 1 := by
    simpa using prob_add_prob_compl (μ := μ) hs
  have hsum_real :
      (μ s).toReal + (μ sᶜ).toReal = 1 := by
    simpa [ENNReal.toReal_add, measure_ne_top μ _] using congrArg ENNReal.toReal hsum
  have hcompl_real : (μ sᶜ).toReal < (1 / 2 : ℝ) := by
    have hcompl' : μ sᶜ < ENNReal.ofReal (1 / 2 : ℝ) := by
      simpa using hcompl
    simpa using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hcompl'
  have hset_real : (1 / 2 : ℝ) ≤ (μ s).toReal := by
    linarith
  have hset : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ s := by
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).2 hset_real
  simpa using hset

/-- If a set contains `0`, then the image of the zero-Dirac rate
function on that set has infimum `0`. -/
private theorem zeroDiracRate_sInf_eq_zero {s : Set ℝ}
    (h0 : (0 : ℝ) ∈ s) :
    sInf ((fun x : ℝ ↦ (zeroDiracRate x : EReal)) '' s) = 0 := by
  apply le_antisymm
  · refine sInf_le ?_
    exact ⟨0, h0, by simp [zeroDiracRate]⟩
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simp [zeroDiracRate, hx0]
    · simp [zeroDiracRate, hx0]

/-- If a set misses `0`, then the image of the zero-Dirac rate
function on that set has infimum `⊤`. -/
private theorem zeroDiracRate_sInf_eq_top {s : Set ℝ}
    (h0 : (0 : ℝ) ∉ s) :
    sInf ((fun x : ℝ ↦ (zeroDiracRate x : EReal)) '' s) = ⊤ := by
  apply le_antisymm le_top
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : x ≠ 0 := by
    intro hxEq
    exact h0 (hxEq ▸ hx)
  simp [zeroDiracRate_of_ne_zero hx0]

/-- Every logarithmic mass term is nonpositive because the
underlying family consists of probability measures. -/
private theorem gaussianStddevFamily_scaledLogMass_nonpos (s : Set ℝ) (ε : PositiveParameter) :
    scaledLogMassAlong (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id s ε ≤ 0 := by
  rw [scaledLogMassAlong_def]
  have hmass :
      (gaussianStddevFamily ε : Measure ℝ) s ≤ 1 := by
    calc
      (gaussianStddevFamily ε : Measure ℝ) s
          ≤ (gaussianStddevFamily ε : Measure ℝ) Set.univ := measure_mono (by simp)
      _ = 1 := by simp [gaussianStddevFamily]
  have hlog :
      ENNReal.log ((gaussianStddevFamily ε : Measure ℝ) s) ≤ 0 := by
    simpa using
      (ENNReal.log_le_log hmass :
        ENNReal.log ((gaussianStddevFamily ε : Measure ℝ) s) ≤ ENNReal.log 1)
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast (le_of_lt ε.2)
  calc
    ((ε : ℝ) : EReal) * ENNReal.log ((gaussianStddevFamily ε : Measure ℝ) s)
        ≤ ((ε : ℝ) : EReal) * 0 := by
            exact mul_le_mul_of_nonneg_left hlog hε
    _ = 0 := by simp

/-- The lower comparison term `ε log (1 / 2)` is eventually above any
strictly negative test value along the positive-parameter filter. -/
private theorem eventually_lt_scaledLogHalf {y : EReal} (hy : y < 0) :
    ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
      y < ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) := by
  have hbase :
      Tendsto (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        (𝓝[>] (0 : ℝ)) (nhds (0 : EReal)) :=
    ENNReal.tendsto_smallNoiseLogConst (b := (1 / 2 : ℝ≥0∞)) (by norm_num) (by simp)
  have hcoe :
      Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) := by
    rw [positiveParameterFilter]
    exact Filter.map_comap_le
  have htendsto :
      Tendsto
        (fun ε : PositiveParameter => ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        positiveParameterFilter (nhds (0 : EReal)) := by
    -- Proof comment: reindex the standard small-noise limit along the positive-parameter filter.
    exact hbase.comp hcoe
  -- Proof comment: `Ioi y` is a neighborhood of `0`, so eventual membership gives the desired
  -- strict inequality against every negative comparison value.
  exact htendsto (Ioi_mem_nhds hy)

/-- The complement-ball logarithmic mass has limsup `⊥`. -/
private theorem gaussianStddevFamily_scaledLogTail_limsup_bot {r : ℝ} (hr : 0 < r) :
    limsup
        (scaledLogMassAlong
          (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id ((Metric.ball 0 r)ᶜ))
        positiveParameterFilter = ⊥ := by
  apply le_antisymm
  · rw [Filter.limsup_le_iff']
    intro y hy
    by_cases hyTop : y = ⊤
    · simp [hyTop]
    obtain ⟨z, hzLeft, hzRight⟩ := exists_between hy
    have hzBot : z ≠ ⊥ := ne_bot_of_gt hzLeft
    have hzTop : z ≠ ⊤ := ne_top_of_lt (hzRight.trans_le le_top)
    let yz : ℝ := z.toReal
    have hyz : ((yz : ℝ) : EReal) < y := by
      rw [EReal.coe_toReal hzTop hzBot]
      exact hzRight
    let k : ℝ := |yz| + Real.log 2 + 1
    let δ : ℝ := min r (min 1 (r ^ 2 / (2 * k)))
    have hkPos : 0 < k := by
      dsimp [k]
      positivity
    have hδPos : 0 < δ := by
      dsimp [δ]
      positivity
    have hcoe :
        Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) := by
      rw [positiveParameterFilter]
      exact Filter.map_comap_le
    have hEventuallySmall :
        ∀ᶠ ε : PositiveParameter in positiveParameterFilter, (ε : ℝ) < δ := by
      -- Proof comment: all three cutoffs are enforced by choosing `ε` in a sufficiently small
      -- right-neighborhood of `0`.
      exact hcoe (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδPos))
    filter_upwards [hEventuallySmall] with ε hεδ
    have hεr : (ε : ℝ) ≤ r := by
      have hδle : δ ≤ r := by
        dsimp [δ]
        exact min_le_left _ _
      linarith
    have hεone : (ε : ℝ) ≤ 1 := by
      have hδle : δ ≤ 1 := by
        dsimp [δ]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hεcut : (ε : ℝ) < r ^ 2 / (2 * k) := by
      have hδle : δ ≤ r ^ 2 / (2 * k) := by
        dsimp [δ]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    have hScaledLe :
        scaledLogMassAlong
            (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id ((Metric.ball 0 r)ᶜ) ε ≤
          (((((ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ))) : ℝ)) : EReal) :=
      gaussianStddevFamily_scaledLogMass_tail_le hr hεr
    have hUpperDenom :
        k < r ^ 2 / (2 * (ε : ℝ)) := by
      have hTwoKPos : 0 < 2 * k := by
        positivity
      have hTwoEpsPos : 0 < 2 * (ε : ℝ) := by
        exact mul_pos (by norm_num) ε.2
      have hmul : (ε : ℝ) * (2 * k) < r ^ 2 := by
        exact (lt_div_iff₀ hTwoKPos).1 hεcut
      exact (lt_div_iff₀ hTwoEpsPos).2 (by nlinarith)
    have hLogTermLe : (ε : ℝ) * Real.log 2 ≤ Real.log 2 := by
      nlinarith [hεone, show 0 ≤ Real.log 2 by positivity]
    have hApproxLtReal :
        (ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ)) < yz := by
      have hStrong :
          |yz| + Real.log 2 + 1 < r ^ 2 / (2 * (ε : ℝ)) := by
        simpa [k, add_assoc, add_left_comm, add_comm] using hUpperDenom
      have hNegAbs : -|yz| - 1 < yz := by
        nlinarith [neg_abs_le yz]
      have hAux : (ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ)) < -|yz| - 1 := by
        nlinarith [hLogTermLe, hStrong]
      exact hAux.trans hNegAbs
    have hApproxLt :
        (((((ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ))) : ℝ)) : EReal) < y := by
      have hToZ :
          (((((ε : ℝ) * Real.log 2 - r ^ 2 / (2 * (ε : ℝ))) : ℝ)) : EReal) < ((yz : ℝ) : EReal) :=
        by exact_mod_cast hApproxLtReal
      exact hToZ.trans hyz
    exact hScaledLe.trans hApproxLt.le
  · exact bot_le

/-- Eventually the escape mass from a fixed ball is smaller than
`1 / 2`. -/
private theorem gaussianStddevFamily_eventually_tailMass_lt_half {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
      (gaussianStddevFamily ε : Measure ℝ) ((Metric.ball 0 r)ᶜ) < (1 / 2 : ℝ≥0∞) := by
  have hConst : 2 * Real.exp (-2 : ℝ) < (1 / 2 : ℝ) := by
    have hExpTwo : (4 : ℝ) < Real.exp 2 := by
      have hExpOne : (2 : ℝ) < Real.exp 1 := by
        have h : (1 : ℝ) + 1 < Real.exp 1 := by
          exact Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        nlinarith
      have hPos : 0 < Real.exp 1 := Real.exp_pos 1
      have hSq : (4 : ℝ) < (Real.exp 1) ^ 2 := by
        nlinarith
      calc
        (4 : ℝ) < (Real.exp 1) ^ 2 := hSq
        _ = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    calc
      2 * Real.exp (-2 : ℝ) = 2 / Real.exp 2 := by rw [Real.exp_neg, div_eq_mul_inv]
      _ < (1 / 2 : ℝ) := by
        exact (div_lt_iff₀ (Real.exp_pos 2)).2 (by nlinarith)
  have hConstENN : ENNReal.ofReal (2 * Real.exp (-2 : ℝ)) < (1 / 2 : ℝ≥0∞) := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hConst
  have hcoe :
      Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) := by
    rw [positiveParameterFilter]
    exact Filter.map_comap_le
  have hEventuallySmall :
      ∀ᶠ ε : PositiveParameter in positiveParameterFilter, (ε : ℝ) < r / 2 := by
    -- Proof comment: the Gaussian tail estimate becomes uniform once `ε` is much smaller than
    -- the fixed radius `r`.
    exact hcoe (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 2 by positivity)))
  filter_upwards [hEventuallySmall] with ε hεsmall
  have hεr : (ε : ℝ) ≤ r := by
    linarith
  have hTail :
      (gaussianStddevFamily ε : Measure ℝ) ((Metric.ball 0 r)ᶜ) ≤
        ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * (ε : ℝ) ^ 2))) :=
    gaussianStddevFamily_tailMass_complBall_le hr hεr
  have hTwoEpsLt : 2 * (ε : ℝ) < r := by
    nlinarith
  have hMulSq : 4 * (ε : ℝ) ^ 2 < r ^ 2 := by
    have hDiffPos : 0 < r - 2 * (ε : ℝ) := by
      linarith
    have hSumPos : 0 < r + 2 * (ε : ℝ) := by
      exact add_pos hr (mul_pos (by norm_num) ε.2)
    have hProdPos : 0 < (r - 2 * (ε : ℝ)) * (r + 2 * (ε : ℝ)) := by
      exact mul_pos hDiffPos hSumPos
    nlinarith
  have hDenPos : 0 < 2 * (ε : ℝ) ^ 2 := by
    have hSqPos : 0 < (ε : ℝ) ^ 2 := by
      exact sq_pos_of_ne_zero (show (ε : ℝ) ≠ 0 by exact ne_of_gt ε.2)
    exact mul_pos (by norm_num) hSqPos
  have hQuotGt : (2 : ℝ) < r ^ 2 / (2 * (ε : ℝ) ^ 2) := by
    exact (lt_div_iff₀ hDenPos).2 (by nlinarith)
  have hExponentLe : -(r ^ 2) / (2 * (ε : ℝ) ^ 2) ≤ (-2 : ℝ) := by
    have hNeg : -(r ^ 2) / (2 * (ε : ℝ) ^ 2) < (-2 : ℝ) := by
      simpa [neg_div] using (neg_lt_neg hQuotGt)
    exact hNeg.le
  have hBoundLe :
      2 * Real.exp (-(r ^ 2) / (2 * (ε : ℝ) ^ 2)) ≤ 2 * Real.exp (-2 : ℝ) := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponentLe) (by positivity)
  have hBoundLt :
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * (ε : ℝ) ^ 2))) < (1 / 2 : ℝ≥0∞) := by
    exact (ENNReal.ofReal_le_ofReal hBoundLe).trans_lt hConstENN
  exact hTail.trans_lt hBoundLt

/-- The rate function that vanishes at `0` and is infinite elsewhere
is a good rate function on `ℝ`. -/
instance instIsGoodZeroDiracRate :
    IsGoodRateFunction zeroDiracRate := by
  refine ⟨?_, ?_⟩
  · -- Lower semicontinuity reduces to the openness of the strict superlevel preimages.
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    by_cases hy : y < (0 : ℝ≥0∞)
    · exact False.elim (not_lt_of_ge bot_le hy)
    · by_cases htop : y = ⊤
      · simp [htop]
      · have hytop : y < ⊤ := lt_of_le_of_ne le_top htop
        have hpre : zeroDiracRate ⁻¹' Set.Ioi y = ({0} : Set ℝ)ᶜ := by
          ext x
          by_cases hx : x = 0
          · simp [zeroDiracRate, hx]
          · constructor
            · intro _
              simp [hx]
            · intro _
              simpa [zeroDiracRate, hx] using hytop
        rw [hpre]
        exact isOpen_ne
  · intro a
    -- Every finite sublevel set is the singleton `{0}`.
    have hsublevel :
        zeroDiracRate ⁻¹' Set.Iic (a : ℝ≥0∞) = ({0} : Set ℝ) := by
      ext x
      by_cases hx : x = 0
      · simp [zeroDiracRate, hx]
      · simp [zeroDiracRate, hx]
    rw [hsublevel]
    exact isCompact_singleton

/-- The centered Gaussian family `μ_ε = 𝒩(0, ε²)` satisfies the large deviations principle
at scale `ε` as `ε ↓ 0` with the good rate function that is `0` at the origin and `∞` elsewhere. -/
theorem gaussianStddevFamily_hasLDPWithGoodRate :
    HasLargeDeviationsPrinciple gaussianStddevFamily zeroDiracRate ∧
      IsGoodRateFunction zeroDiracRate := by
  refine ⟨?_, instIsGoodZeroDiracRate⟩
  refine
    { lowerSemicontinuous := instIsGoodZeroDiracRate.lowerSemicontinuous
      open_lower_bound := ?_
      closed_upper_bound := ?_ }
  · intro U hU
    by_cases h0 : (0 : ℝ) ∈ U
    · rw [zeroDiracRate_sInf_eq_zero h0, neg_zero]
      rw [Filter.le_liminf_iff']
      intro y hy
      rcases Metric.isOpen_iff.mp hU 0 h0 with ⟨r, hr, hBallSub⟩
      have hHalfMass :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            (1 / 2 : ℝ≥0∞) ≤ (gaussianStddevFamily ε : Measure ℝ) U := by
        have hTail :
            ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
              (gaussianStddevFamily ε : Measure ℝ) Uᶜ < (1 / 2 : ℝ≥0∞) := by
          filter_upwards [gaussianStddevFamily_eventually_tailMass_lt_half hr] with ε hε
          have hComplSub : Uᶜ ⊆ (Metric.ball 0 r)ᶜ := by
            intro x hxU hxBall
            exact hxU (hBallSub hxBall)
          exact lt_of_le_of_lt (measure_mono hComplSub) hε
        filter_upwards [hTail] with ε hε
        exact one_half_le_measure_of_compl_lt_half
          (μ := (gaussianStddevFamily ε : Measure ℝ)) (s := U) hU.measurableSet hε
      have hCompare :
          ∀ᶠ ε : PositiveParameter in positiveParameterFilter,
            ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) ≤
              scaledLogMassAlong
                (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id U ε := by
        filter_upwards [hHalfMass] with ε hε
        have hεNonneg : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
          exact_mod_cast le_of_lt ε.2
        calc
          ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) ≤
              ((ε : ℝ) : EReal) *
                ENNReal.log ((gaussianStddevFamily ε : Measure ℝ) U) := by
                  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hε) hεNonneg
          _ = scaledLogMassAlong
                (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id U ε := by
                  simp [scaledLogMassAlong_def]
      filter_upwards [eventually_lt_scaledLogHalf hy, hCompare] with ε hyε hε
      exact hyε.le.trans hε
    · rw [zeroDiracRate_sInf_eq_top h0, EReal.neg_top]
      exact bot_le
  · intro C hC
    by_cases h0 : (0 : ℝ) ∈ C
    · rw [zeroDiracRate_sInf_eq_zero h0, neg_zero]
      exact limsup_le_of_le (by isBoundedDefault) <|
        Eventually.of_forall fun ε ↦ gaussianStddevFamily_scaledLogMass_nonpos C ε
    · rcases exists_pos_le_abs_of_isClosed_of_zero_not_mem hC h0 with ⟨r, hr, hsep⟩
      have hSubset : C ⊆ (Metric.ball 0 r)ᶜ := by
        intro x hx
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hsep x hx
      rw [zeroDiracRate_sInf_eq_top h0, EReal.neg_top]
      calc
        Filter.limsup
            (scaledLogMassAlong
              (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id C)
            positiveParameterFilter
            ≤ Filter.limsup
                (scaledLogMassAlong
                  (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id ((Metric.ball 0 r)ᶜ))
                positiveParameterFilter := by
                  exact limsup_le_limsup <|
                    Eventually.of_forall fun ε ↦
                      scaledLogMassAlong_mono
                        (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) id hSubset ε
        _ = ⊥ := gaussianStddevFamily_scaledLogTail_limsup_bot hr

/-- The open half-line `(0, ∞)` witnesses that the lower bound in the large deviations principle
can be strict for `μ_ε = 𝒩(0, ε²)`. -/
theorem gaussianStddevFamily_ldp_lowerBound_strict :
    -sInf ((fun x : ℝ ↦ (zeroDiracRate x : EReal)) '' Set.Ioi (0 : ℝ)) <
      liminf
        (scaledLogMassAlong (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) (fun ε ↦ ε)
          (Set.Ioi (0 : ℝ)))
        positiveParameterFilter := by
  rw [zeroDiracRate_sInf_eq_top (s := Set.Ioi (0 : ℝ)) (by simp), EReal.neg_top]
  have hNonneg :
      (0 : EReal) ≤
        liminf
          (scaledLogMassAlong
            (fun ε ↦ (gaussianStddevFamily ε : Measure ℝ)) (fun ε ↦ ε)
            (Set.Ioi (0 : ℝ)))
          positiveParameterFilter := by
    rw [Filter.le_liminf_iff']
    intro y hy
    filter_upwards [eventually_lt_scaledLogHalf hy] with ε hyε
    -- Proof comment: the event mass on the positive half-line is exactly `1 / 2` for every `ε`.
    simpa [scaledLogMassAlong_def, gaussianStddevFamily_positiveHalfline_mass ε] using hyε.le
  -- Proof comment: the rate side is `⊥`, while the exponent liminf is at least `0`.
  exact lt_of_lt_of_le (by simp) hNonneg

/-- The Gaussian law with mean `m` and variance `ε > 0`. -/
private noncomputable def shiftedGaussianFamily (m : ℝ) (ε : PositiveParameter) : Measure ℝ :=
  gaussianReal m (Real.toNNReal (ε : ℝ))

/-- The quadratic Gaussian rate `x ↦ (x - m)^2 / 2`, valued in `ℝ≥0∞`. -/
@[expose] noncomputable def shiftedGaussianRate (m x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((x - m) ^ (2 : ℕ)) / 2)

/-- The scaled logarithmic correction `ε log (1 / 2)` for a half-weight branch. -/
private noncomputable def halfWeightCorrection (ε : PositiveParameter) : EReal :=
  ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞)

/-- Forgetting the positivity subtype sends the positive-parameter
filter back to the standard right-neighborhood filter at `0`. -/
private theorem map_positiveParameterFilter :
    Filter.map ((↑) : PositiveParameter → ℝ) positiveParameterFilter = 𝓝[>] (0 : ℝ) := by
  -- Proof comment: `positiveParameterFilter` is defined as the comap of the subtype coercion, and
  -- the coercion range is exactly `(0, ∞)`, which is a member of `𝓝[>] 0`.
  rw [positiveParameterFilter]
  refine Filter.map_comap_of_mem ?_
  simpa only [PositiveParameter, Subtype.range_coe] using
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))

/-- The Gaussian-mixture family
`μ_ε = (1 / 2) N(-1, ε) + (1 / 2) N(1, ε)`, indexed by `ε > 0`. -/
@[expose] noncomputable def gaussianMixtureMeasure (ε : PositiveParameter) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (-1) (Real.toNNReal ε) +
    (1 / 2 : ℝ≥0∞) • gaussianReal 1 (Real.toNNReal ε)

/-- The rate function `x ↦ (1 / 2) min ((x + 1)^2, (x - 1)^2)`, valued in
`ℝ≥0∞`. -/
@[expose] noncomputable def twoWellGaussianRate (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 : ℝ) / 2) * min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)))

/-- Expanding `gaussianMixtureMeasure` gives the explicit symmetric mixture of the
two Gaussian laws centered at `-1` and `1` with variance parameter `ε`. -/
theorem gaussianMixtureMeasure_apply (ε : PositiveParameter) :
    gaussianMixtureMeasure ε =
      (1 / 2 : ℝ≥0∞) • gaussianReal (-1) (Real.toNNReal ε) +
        (1 / 2 : ℝ≥0∞) • gaussianReal 1 (Real.toNNReal ε) := by
  -- This is just the defining expansion of the mixture family.
  rfl

/-- Each Gaussian mixture `μ_ε` is a probability measure. -/
instance instIsProbabilityMeasureGaussianMixture (ε : PositiveParameter) :
    IsProbabilityMeasure (gaussianMixtureMeasure ε) := by
  refine ⟨by
    simp [gaussianMixtureMeasure, one_div, ENNReal.inv_two_add_inv_two]
  ⟩

/-- Expanding `twoWellGaussianRate` gives the explicit formula
`x ↦ (1 / 2) min ((x + 1)^2, (x - 1)^2)`. -/
theorem twoWellGaussianRate_apply (x : ℝ) :
    twoWellGaussianRate x =
      ENNReal.ofReal (((1 : ℝ) / 2) * min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ))) := by
  -- This is the defining formula for the two-well quadratic rate.
  rfl

/-- The finite sublevel sets of the two-well quadratic rate are the
union of the compact intervals around the wells at `-1` and `1`. -/
theorem twoWellGaussianRate_sublevel_eq_union_Icc (a : ℝ≥0) :
    twoWellGaussianRate ⁻¹' Set.Iic (a : ℝ≥0∞) =
      Set.Icc (-1 - Real.sqrt (2 * (a : ℝ))) (-1 + Real.sqrt (2 * (a : ℝ))) ∪
        Set.Icc (1 - Real.sqrt (2 * (a : ℝ))) (1 + Real.sqrt (2 * (a : ℝ))) := by
  ext x
  constructor
  · intro hx
    -- Convert the `ℝ≥0∞` inequality into the corresponding real quadratic bound.
    have hx' :
        ((1 : ℝ) / 2) * min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)) ≤ (a : ℝ) := by
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hx
    have hmin : min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)) ≤ 2 * (a : ℝ) := by
      nlinarith
    rcases min_le_iff.mp hmin with hleft | hright
    · -- If the left branch is cheaper, `x` lies in the interval around `-1`.
      have hleftBounds :
          -Real.sqrt (2 * (a : ℝ)) ≤ x + 1 ∧ x + 1 ≤ Real.sqrt (2 * (a : ℝ)) := by
        exact (Real.sq_le (by positivity : 0 ≤ 2 * (a : ℝ))).mp hleft
      rcases hleftBounds with ⟨hlo, hhi⟩
      exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · -- If the right branch is cheaper, `x` lies in the interval around `1`.
      have hrightBounds :
          -Real.sqrt (2 * (a : ℝ)) ≤ x - 1 ∧ x - 1 ≤ Real.sqrt (2 * (a : ℝ)) := by
        exact (Real.sq_le (by positivity : 0 ≤ 2 * (a : ℝ))).mp hright
      rcases hrightBounds with ⟨hlo, hhi⟩
      exact Or.inr ⟨by nlinarith, by nlinarith⟩
  · intro hx
    rcases hx with hx | hx
    · -- Membership in the left interval gives a quadratic bound for the left branch.
      have hleft :
          (x + 1) ^ (2 : ℕ) ≤ 2 * (a : ℝ) := by
        refine (Real.sq_le (by positivity : 0 ≤ 2 * (a : ℝ))).mpr ?_
        rcases hx with ⟨hlo, hhi⟩
        exact ⟨by nlinarith, by nlinarith⟩
      have hmin : min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)) ≤ 2 * (a : ℝ) := by
        exact le_trans (min_le_left _ _) hleft
      have hx' :
          ((1 : ℝ) / 2) * min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)) ≤ (a : ℝ) := by
        nlinarith
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).2 hx'
    · -- Membership in the right interval gives the symmetric quadratic bound.
      have hright :
          (x - 1) ^ (2 : ℕ) ≤ 2 * (a : ℝ) := by
        refine (Real.sq_le (by positivity : 0 ≤ 2 * (a : ℝ))).mpr ?_
        rcases hx with ⟨hlo, hhi⟩
        exact ⟨by nlinarith, by nlinarith⟩
      have hmin : min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)) ≤ 2 * (a : ℝ) := by
        exact le_trans (min_le_right _ _) hright
      have hx' :
          ((1 : ℝ) / 2) * min ((x + 1) ^ (2 : ℕ)) ((x - 1) ^ (2 : ℕ)) ≤ (a : ℝ) := by
        nlinarith
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).2 hx'

/-- Reindexing the centered exponent by positive parameters is just
composition with the subtype coercion. -/
private theorem centeredGaussianPositiveExponent_eq (s : Set ℝ) :
    scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id s =
      gaussianSmallVarianceLogMass s ∘ ((↑) : PositiveParameter → ℝ) := by
  -- Proof comment: both sides expand to the same term `ε * log μ_ε(s)` once the subtype coercion
  -- is unfolded.
  funext ε
  rfl

/-- The centered Gaussian open-set LDP lower bound rewritten on the
positive-parameter filter. -/
private theorem centeredGaussianPositive_openLowerBound {U : Set ℝ} (hU : IsOpen U) :
    -sInf (gaussianRateEReal '' U) ≤
      Filter.liminf (scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id U)
        positiveParameterFilter := by
  rw [centeredGaussianPositiveExponent_eq]
  rw [Filter.liminf_comp, map_positiveParameterFilter]
  exact gaussian_ldp_lowerBound U hU

/-- The centered Gaussian closed-set LDP upper bound rewritten on the
positive-parameter filter. -/
private theorem centeredGaussianPositive_closedUpperBound {C : Set ℝ} (hC : IsClosed C) :
    Filter.limsup (scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id C)
        positiveParameterFilter ≤
      -sInf (gaussianRateEReal '' C) := by
  rw [centeredGaussianPositiveExponent_eq]
  rw [Filter.limsup_comp, map_positiveParameterFilter]
  exact gaussian_ldp_upperBound C hC

/-- The shifted Gaussian branch is the translated centered branch on
measurable events. -/
private theorem shiftedGaussianFamily_apply_eq_centeredPreimage (m : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (ε : PositiveParameter) :
    shiftedGaussianFamily m ε s =
      centeredGaussianReal (ε : ℝ) (((fun x : ℝ ↦ x + m) ⁻¹' s)) := by
  -- Proof comment: rewrite `N(m, ε)` as the pushforward of `N(0, ε)` under `x ↦ x + m`, then
  -- evaluate the mapped measure on the event `s`.
  have hmap :
      (centeredGaussianReal (ε : ℝ)).map (fun x : ℝ ↦ x + m) =
        shiftedGaussianFamily m ε := by
    simpa [centeredGaussianReal, shiftedGaussianFamily] using
      (ProbabilityTheory.gaussianReal_map_add_const
        (μ := (0 : ℝ)) (v := Real.toNNReal (ε : ℝ)) (y := m))
  rw [← hmap]
  rw [Measure.map_apply (by fun_prop) hs]

/-- Translating the event by `x ↦ x + m` transports the centered
quadratic image to the shifted branch-rate image. -/
private theorem centeredRateImage_preimage_add_const (m : ℝ) (s : Set ℝ) :
    gaussianRateEReal '' ((fun x : ℝ ↦ x + m) ⁻¹' s) =
      (fun x : ℝ ↦ (shiftedGaussianRate m x : EReal)) '' s := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + m, hx, ?_⟩
    simp [gaussianRateEReal, gaussianRate, shiftedGaussianRate]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - m, ?_, ?_⟩
    · simpa using hx
    · simp [gaussianRateEReal, gaussianRate,
        shiftedGaussianRate]

/-- Each shifted Gaussian branch satisfies the open-set LDP lower
bound with its quadratic branch rate. -/
private theorem shiftedGaussian_openLowerBound (m : ℝ) {U : Set ℝ} (hU : IsOpen U) :
    -sInf ((fun x : ℝ ↦ (shiftedGaussianRate m x : EReal)) '' U) ≤
      Filter.liminf
        (scaledLogMassAlong (shiftedGaussianFamily m) id U) positiveParameterFilter := by
  let V : Set ℝ := ((fun x : ℝ ↦ x + m) ⁻¹' U)
  have hV : IsOpen V := by
    simpa [V] using hU.preimage (continuous_id.add_const m)
  have hCentered :
      -sInf (gaussianRateEReal '' V) ≤
        Filter.liminf (scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id V)
          positiveParameterFilter :=
    centeredGaussianPositive_openLowerBound hV
  have hMass :
      scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id V =
        scaledLogMassAlong (shiftedGaussianFamily m) id U := by
    funext ε
    rw [scaledLogMassAlong_def, scaledLogMassAlong_def,
      shiftedGaussianFamily_apply_eq_centeredPreimage (m := m) (s := U) hU.measurableSet ε]
  have hRate :
      gaussianRateEReal '' V =
        (fun x : ℝ ↦ (shiftedGaussianRate m x : EReal)) '' U := by
    simpa [V] using centeredRateImage_preimage_add_const m U
  rw [hRate, hMass] at hCentered
  exact hCentered

/-- Each shifted Gaussian branch satisfies the closed-set LDP
upper bound with its quadratic branch rate. -/
private theorem shiftedGaussian_closedUpperBound (m : ℝ) {C : Set ℝ} (hC : IsClosed C) :
    Filter.limsup (scaledLogMassAlong (shiftedGaussianFamily m) id C) positiveParameterFilter ≤
      -sInf ((fun x : ℝ ↦ (shiftedGaussianRate m x : EReal)) '' C) := by
  let V : Set ℝ := ((fun x : ℝ ↦ x + m) ⁻¹' C)
  have hV : IsClosed V := by
    simpa [V] using hC.preimage (continuous_id.add_const m)
  have hCentered :
      Filter.limsup (scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id V)
        positiveParameterFilter ≤
      -sInf (gaussianRateEReal '' V) :=
    centeredGaussianPositive_closedUpperBound hV
  have hMass :
      scaledLogMassAlong (fun ε : PositiveParameter ↦ centeredGaussianReal ε) id V =
        scaledLogMassAlong (shiftedGaussianFamily m) id C := by
    funext ε
    rw [scaledLogMassAlong_def, scaledLogMassAlong_def,
      shiftedGaussianFamily_apply_eq_centeredPreimage (m := m) (s := C) hC.measurableSet ε]
  have hRate :
      gaussianRateEReal '' V =
        (fun x : ℝ ↦ (shiftedGaussianRate m x : EReal)) '' C := by
    simpa [V] using centeredRateImage_preimage_add_const m C
  rw [hMass, hRate] at hCentered
  exact hCentered

/-- For each fixed mean `m`, the Gaussian with variance `ε` satisfies the large deviations
principle as `ε ↓ 0`, with quadratic rate `x ↦ (x - m)^2 / 2`. -/
theorem gaussianReal_smallVariance_hasLDP (m : ℝ) :
    HasLargeDeviationsPrinciple
      (fun ε ↦ ⟨gaussianReal m (Real.toNNReal ε), inferInstance⟩)
      (shiftedGaussianRate m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.continuous_ofReal.comp
      (((continuous_id.sub (continuous_const (y := m))).pow 2).div_const (2 : ℝ))).lowerSemicontinuous
  · intro U hU
    exact shiftedGaussian_openLowerBound m hU
  · intro C hC
    exact shiftedGaussian_closedUpperBound m hC

/-- The left branch rate is the quadratic cost around the well at `-1`. -/
private theorem shiftedQuadraticRate_negOne (x : ℝ) :
    shiftedGaussianRate (-1) x = ENNReal.ofReal (((x + 1) ^ (2 : ℕ)) / 2) := by
  -- Proof comment: unfold the centered quadratic branch and normalize `x - (-1)` to `x + 1`.
  rw [shiftedGaussianRate]
  congr 1
  ring_nf

/-- The right branch rate is the quadratic cost around the well at
`1`. -/
private theorem shiftedQuadraticRate_one (x : ℝ) :
    shiftedGaussianRate 1 x = ENNReal.ofReal (((x - 1) ^ (2 : ℕ)) / 2) := by
  -- Proof comment: the branch centered at `1` already has the target normal form.
  rfl

/-- The two-well rate is the pointwise minimum of the left and right
quadratic branch rates. -/
private theorem twoWellGaussianRate_eq_min (x : ℝ) :
    twoWellGaussianRate x =
      min (shiftedGaussianRate (-1) x) (shiftedGaussianRate 1 x) := by
  -- Proof comment: compare the left and right quadratic wells pointwise and normalize the branch
  -- that realizes the minimum.
  let a : ℝ := (x + 1) ^ (2 : ℕ)
  let b : ℝ := (x - 1) ^ (2 : ℕ)
  rcases le_total a b with hab | hba
  · rw [twoWellGaussianRate, shiftedQuadraticRate_negOne, shiftedQuadraticRate_one,
      min_eq_left hab, min_eq_left]
    · congr 1
      dsimp [a]
      ring
    · exact ENNReal.ofReal_le_ofReal <| by
        dsimp [a, b] at hab ⊢
        nlinarith
  · rw [twoWellGaussianRate, shiftedQuadraticRate_negOne, shiftedQuadraticRate_one,
      min_eq_right hba, min_eq_right]
    · congr 1
      dsimp [b]
      ring
    · exact ENNReal.ofReal_le_ofReal <| by
        dsimp [a, b] at hba ⊢
        nlinarith

/-- The two-well quadratic rate function is a good rate function on `ℝ`. -/
instance instIsGoodTwoWellGaussianRate :
    IsGoodRateFunction twoWellGaussianRate := by
  refine ⟨?_, ?_⟩
  · -- Proof comment: the two-well quadratic cost is continuous as the minimum of two continuous
    -- quadratics, so its `ENNReal.ofReal` lift is lower semicontinuous.
    have hEq :
        twoWellGaussianRate =
          fun x : ℝ ↦
            min (ENNReal.ofReal (((x + 1) ^ (2 : ℕ)) / 2))
              (ENNReal.ofReal (((x - 1) ^ (2 : ℕ)) / 2)) := by
      funext x
      let a : ℝ := (x + 1) ^ (2 : ℕ)
      let b : ℝ := (x - 1) ^ (2 : ℕ)
      rcases le_total a b with hab | hba
      · rw [twoWellGaussianRate, min_eq_left hab, min_eq_left]
        · congr 1
          dsimp [a]
          ring
        · exact ENNReal.ofReal_le_ofReal <| by
            dsimp [a, b] at hab ⊢
            nlinarith
      · rw [twoWellGaussianRate, min_eq_right hba, min_eq_right]
        · congr 1
          dsimp [b]
          ring
        · exact ENNReal.ofReal_le_ofReal <| by
            dsimp [a, b] at hba ⊢
            nlinarith
    have hcontLeft :
        Continuous fun x : ℝ ↦ ENNReal.ofReal (((x + 1) ^ (2 : ℕ)) / 2) := by
      exact ENNReal.continuous_ofReal.comp
        (((continuous_id.add_const 1).pow 2).div_const (2 : ℝ))
    have hcontRight :
        Continuous fun x : ℝ ↦ ENNReal.ofReal (((x - 1) ^ (2 : ℕ)) / 2) := by
      exact ENNReal.continuous_ofReal.comp
        (((continuous_id.sub (continuous_const (y := (1 : ℝ)))).pow 2).div_const (2 : ℝ))
    rw [hEq]
    exact (hcontLeft.min hcontRight).lowerSemicontinuous
  · intro a
    -- Proof comment: the explicit sublevel description is a union of two compact intervals.
    rw [twoWellGaussianRate_sublevel_eq_union_Icc]
    exact isCompact_Icc.union isCompact_Icc

/-- Taking the infimum over the two-well rate on a set is the same as
taking the minimum of the two branch infima. -/
private theorem sInf_image_twoWellGaussianRate_eq_min (s : Set ℝ) :
    sInf ((fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' s) =
      min (sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' s))
        (sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' s)) := by
  have hmin (x : ℝ) :
      (twoWellGaussianRate x : EReal) =
        min (shiftedGaussianRate (-1) x : EReal) (shiftedGaussianRate 1 x : EReal) := by
    rw [twoWellGaussianRate_eq_min, Monotone.map_min (f := fun z : ℝ≥0∞ ↦ (z : EReal))]
    exact fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  refine le_antisymm ?_ ?_
  · -- Proof comment: the infimum of the minimum is below each branch infimum separately.
    refine le_min ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      have hminMem :
          min (shiftedGaussianRate (-1) x : EReal) (shiftedGaussianRate 1 x : EReal) ∈
            (fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' s := by
        refine ⟨x, hx, ?_⟩
        exact hmin x
      exact (sInf_le hminMem).trans (min_le_left _ _)
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      have hminMem :
          min (shiftedGaussianRate (-1) x : EReal) (shiftedGaussianRate 1 x : EReal) ∈
            (fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' s := by
        refine ⟨x, hx, ?_⟩
        exact hmin x
      exact (sInf_le hminMem).trans (min_le_right _ _)
  · -- Proof comment: each branch infimum is below the corresponding branch value at every point
    -- of `s`, so their minimum is below the two-well value there.
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    calc
      min (sInf ((fun x ↦ (shiftedGaussianRate (-1) x : EReal)) '' s))
          (sInf ((fun x ↦ (shiftedGaussianRate 1 x : EReal)) '' s)) ≤
          min (shiftedGaussianRate (-1) x : EReal) (shiftedGaussianRate 1 x : EReal) := by
            exact min_le_min
              (sInf_le ⟨x, hx, rfl⟩)
              (sInf_le ⟨x, hx, rfl⟩)
      _ = (twoWellGaussianRate x : EReal) := by
            exact (hmin x).symm

/-- Averaging two nonnegative masses with equal weights never exceeds
their maximum. -/
private theorem halfAdd_halfMul_le_max (a b : ℝ≥0∞) :
    (1 / 2 : ℝ≥0∞) * a + (1 / 2 : ℝ≥0∞) * b ≤ max a b := by
  -- Proof comment: both weighted terms are bounded by the same weighted maximum, and the two
  -- weights add up to `1`.
  calc
    (1 / 2 : ℝ≥0∞) * a + (1 / 2 : ℝ≥0∞) * b ≤
        (1 / 2 : ℝ≥0∞) * max a b + (1 / 2 : ℝ≥0∞) * max a b := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = max a b := by
      have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
        simpa [one_div] using ENNReal.inv_two_add_inv_two
      rw [← add_mul, hhalf, one_mul]

/-- The fixed branch-weight correction `ε log(1 / 2)` vanishes in the
small-noise limit. -/
private theorem halfWeightCorrection_tendsto_zero :
    Tendsto halfWeightCorrection positiveParameterFilter (nhds (0 : EReal)) := by
  -- Proof comment: the deterministic correction is exactly the constant-log term from
  -- `ENNReal.tendsto_smallNoiseLogConst`, reindexed by positive parameters.
  have hbase :
      Tendsto (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
        (𝓝[>] (0 : ℝ)) (nhds (0 : EReal)) :=
    ENNReal.tendsto_smallNoiseLogConst (b := (1 / 2 : ℝ≥0∞)) (by norm_num) (by simp)
  have hcoe : Tendsto ((↑) : PositiveParameter → ℝ) positiveParameterFilter (𝓝[>] (0 : ℝ)) := by
    show Filter.map _ _ ≤ _
    rw [map_positiveParameterFilter]
  change Tendsto
    (fun ε : PositiveParameter => ((ε : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞))
    positiveParameterFilter (nhds (0 : EReal))
  exact hbase.comp hcoe

/-- A selected Gaussian branch contributes to the mixture up to the
vanishing logarithmic correction from its weight `1 / 2`. -/
private theorem branchExponent_add_halfWeightCorrection_le_mixture (m : ℝ)
    (hm : m = -1 ∨ m = 1) {s : Set ℝ} :
    ∀ ε : PositiveParameter,
      scaledLogMassAlong (shiftedGaussianFamily m) id s ε + halfWeightCorrection ε ≤
        scaledLogMassAlong (fun ε ↦ gaussianMixtureMeasure ε) id s ε := by
  intro ε
  -- Proof comment: the chosen branch contributes with weight `1 / 2` inside the mixture, so the
  -- logarithmic exponent differs only by the additive correction `ε log (1 / 2)`.
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hmass :
      (1 / 2 : ℝ≥0∞) * shiftedGaussianFamily m ε s ≤ gaussianMixtureMeasure ε s := by
    rw [gaussianMixtureMeasure_apply, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply]
    rcases hm with rfl | rfl
    · exact le_self_add
    · exact le_add_self
  calc
    scaledLogMassAlong (shiftedGaussianFamily m) id s ε + halfWeightCorrection ε
        = ((ε : ℝ) : EReal) *
            (ENNReal.log (shiftedGaussianFamily m ε s) + ENNReal.log (1 / 2 : ℝ≥0∞)) := by
              rw [scaledLogMassAlong_def, halfWeightCorrection]
              simp only [id_eq]
              rw [← EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = ((ε : ℝ) : EReal) * ENNReal.log
          ((1 / 2 : ℝ≥0∞) * shiftedGaussianFamily m ε s) := by
            rw [ENNReal.log_mul_add]
            exact congrArg (((ε : ℝ) : EReal) * ·) (add_comm _ _)
    _ ≤ ((ε : ℝ) : EReal) * ENNReal.log (gaussianMixtureMeasure ε s) := by
          exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hmass) hε
    _ = scaledLogMassAlong (fun ε ↦ gaussianMixtureMeasure ε) id s ε := by
          simp [scaledLogMassAlong_def]

/-- The mixture exponent is pointwise bounded above by the maximum of
the two branch exponents. -/
private theorem mixtureExponent_le_maxBranches {s : Set ℝ} :
    ∀ ε : PositiveParameter,
      scaledLogMassAlong (fun ε ↦ gaussianMixtureMeasure ε) id s ε ≤
        max (scaledLogMassAlong (shiftedGaussianFamily (-1)) id s ε)
          (scaledLogMassAlong (shiftedGaussianFamily 1) id s ε) := by
  intro ε
  -- Proof comment: the event mass under the mixture is bounded by the maximum branch mass, and
  -- multiplication by the nonnegative parameter preserves the order and the `max`.
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hmass :
      gaussianMixtureMeasure ε s ≤
        max (shiftedGaussianFamily (-1) ε s) (shiftedGaussianFamily 1 ε s) := by
    rw [gaussianMixtureMeasure_apply, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply]
    exact halfAdd_halfMul_le_max _ _
  have hmul : Monotone fun x : EReal ↦ ((ε : ℝ) : EReal) * x :=
    monotone_mul_left_of_nonneg hε
  calc
    scaledLogMassAlong (fun ε ↦ gaussianMixtureMeasure ε) id s ε
        = ((ε : ℝ) : EReal) * ENNReal.log (gaussianMixtureMeasure ε s) := by
            simp [scaledLogMassAlong_def]
    _ ≤ ((ε : ℝ) : EReal) *
        max (ENNReal.log (shiftedGaussianFamily (-1) ε s))
          (ENNReal.log (shiftedGaussianFamily 1 ε s)) := by
            exact mul_le_mul_of_nonneg_left
              ((ENNReal.log_le_log hmass).trans <| le_of_eq ENNReal.log_monotone.map_max) hε
    _ = max (((ε : ℝ) : EReal) * ENNReal.log (shiftedGaussianFamily (-1) ε s))
          (((ε : ℝ) : EReal) * ENNReal.log (shiftedGaussianFamily 1 ε s)) := by
            rw [hmul.map_max]
    _ = max (scaledLogMassAlong (shiftedGaussianFamily (-1)) id s ε)
          (scaledLogMassAlong (shiftedGaussianFamily 1) id s ε) := by
            simp [scaledLogMassAlong_def]

/-- The open-set LDP lower bound for the symmetric Gaussian mixture. -/
private theorem gaussianMixture_openLowerBound {U : Set ℝ} (hU : IsOpen U) :
    -sInf ((fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' U) ≤
      Filter.liminf (scaledLogMassAlong
        (fun ε ↦ gaussianMixtureMeasure ε) id U) positiveParameterFilter := by
  have hCorrection :
      Filter.liminf halfWeightCorrection positiveParameterFilter = 0 :=
    halfWeightCorrection_tendsto_zero.liminf_eq
  have hLeftBranch :
      -sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U) ≤
        Filter.liminf (scaledLogMassAlong
          (fun ε ↦ gaussianMixtureMeasure ε) id U) positiveParameterFilter := by
    -- Proof comment: add the vanishing branch-weight correction to the left-branch lower bound,
    -- then compare the corrected branch exponent with the mixture exponent.
    calc
      -sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U)
          = -sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U) + 0 := by
              simp
      _ = -sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U) +
            Filter.liminf halfWeightCorrection positiveParameterFilter := by
              rw [hCorrection]
      _ ≤ Filter.liminf (scaledLogMassAlong (shiftedGaussianFamily (-1)) id U)
            positiveParameterFilter +
            Filter.liminf halfWeightCorrection positiveParameterFilter := by
              rw [hCorrection, add_zero, add_zero]
              exact (gaussianReal_smallVariance_hasLDP (-1)).open_lower_bound hU
      _ ≤ Filter.liminf
            (fun ε : PositiveParameter ↦
              scaledLogMassAlong (shiftedGaussianFamily (-1)) id U ε +
                halfWeightCorrection ε)
            positiveParameterFilter := by
              exact EReal.le_liminf_add
                (u := scaledLogMassAlong (shiftedGaussianFamily (-1)) id U)
                (v := halfWeightCorrection) (f := positiveParameterFilter)
      _ ≤ Filter.liminf (scaledLogMassAlong
            (fun ε ↦ gaussianMixtureMeasure ε) id U) positiveParameterFilter := by
              exact liminf_le_liminf <|
                Eventually.of_forall fun ε ↦
                  branchExponent_add_halfWeightCorrection_le_mixture (-1) (Or.inl rfl) ε
  have hRightBranch :
      -sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U) ≤
        Filter.liminf (scaledLogMassAlong
          (fun ε ↦ gaussianMixtureMeasure ε) id U) positiveParameterFilter := by
    -- Proof comment: the same comparison applies to the right branch centered at `1`.
    calc
      -sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U)
          = -sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U) + 0 := by
              simp
      _ = -sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U) +
            Filter.liminf halfWeightCorrection positiveParameterFilter := by
              rw [hCorrection]
      _ ≤ Filter.liminf (scaledLogMassAlong (shiftedGaussianFamily 1) id U)
            positiveParameterFilter +
            Filter.liminf halfWeightCorrection positiveParameterFilter := by
              rw [hCorrection, add_zero, add_zero]
              exact (gaussianReal_smallVariance_hasLDP 1).open_lower_bound hU
      _ ≤ Filter.liminf
            (fun ε : PositiveParameter ↦
              scaledLogMassAlong (shiftedGaussianFamily 1) id U ε +
                halfWeightCorrection ε)
            positiveParameterFilter := by
              exact EReal.le_liminf_add
                (u := scaledLogMassAlong (shiftedGaussianFamily 1) id U)
                (v := halfWeightCorrection) (f := positiveParameterFilter)
      _ ≤ Filter.liminf (scaledLogMassAlong
            (fun ε ↦ gaussianMixtureMeasure ε) id U) positiveParameterFilter := by
              exact liminf_le_liminf <|
                Eventually.of_forall fun ε ↦
                  branchExponent_add_halfWeightCorrection_le_mixture 1 (Or.inr rfl) ε
  have hRate :
      -sInf ((fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' U) =
        max (-sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U))
          (-sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U)) := by
    -- Proof comment: the exact `sInf = min` identity turns the target into the maximum of the
    -- two branch lower bounds.
    rw [sInf_image_twoWellGaussianRate_eq_min]
    simpa using
      (EReal.max_neg_neg
        (sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U))
        (sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U))).symm
  calc
    -sInf ((fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' U)
        = max (-sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' U))
            (-sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' U)) := hRate
    _ ≤ Filter.liminf (scaledLogMassAlong
          (fun ε ↦ gaussianMixtureMeasure ε) id U) positiveParameterFilter :=
      max_le hLeftBranch hRightBranch

/-- The closed-set LDP upper bound for the symmetric Gaussian
mixture. -/
private theorem gaussianMixture_closedUpperBound {C : Set ℝ} (hC : IsClosed C) :
    Filter.limsup (scaledLogMassAlong
      (fun ε ↦ gaussianMixtureMeasure ε) id C) positiveParameterFilter ≤
      -sInf ((fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' C) := by
  -- Proof comment: the mixture exponent is bounded by the pointwise maximum of the branch
  -- exponents, and `limsup` of that maximum is the maximum of the branch `limsup`s.
  calc
    Filter.limsup (scaledLogMassAlong
      (fun ε ↦ gaussianMixtureMeasure ε) id C) positiveParameterFilter
        ≤ Filter.limsup
            (fun ε : PositiveParameter ↦
              max (scaledLogMassAlong (shiftedGaussianFamily (-1)) id C ε)
                (scaledLogMassAlong (shiftedGaussianFamily 1) id C ε))
            positiveParameterFilter := by
              exact limsup_le_limsup <|
                Eventually.of_forall fun ε ↦ mixtureExponent_le_maxBranches (s := C) ε
    _ = max
          (Filter.limsup (scaledLogMassAlong (shiftedGaussianFamily (-1)) id C)
            positiveParameterFilter)
          (Filter.limsup (scaledLogMassAlong (shiftedGaussianFamily 1) id C)
            positiveParameterFilter) := by
              simpa using
                (limsup_max
                  (f := positiveParameterFilter)
                  (u := scaledLogMassAlong (shiftedGaussianFamily (-1)) id C)
                  (v := scaledLogMassAlong (shiftedGaussianFamily 1) id C))
    _ ≤ max
          (-sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' C))
          (-sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' C)) := by
            exact max_le_max
              ((gaussianReal_smallVariance_hasLDP (-1)).closed_upper_bound hC)
              ((gaussianReal_smallVariance_hasLDP 1).closed_upper_bound hC)
    _ = -sInf ((fun x : ℝ ↦ (twoWellGaussianRate x : EReal)) '' C) := by
          rw [sInf_image_twoWellGaussianRate_eq_min]
          simpa using
            (EReal.max_neg_neg
              (sInf ((fun x : ℝ ↦ (shiftedGaussianRate (-1) x : EReal)) '' C))
              (sInf ((fun x : ℝ ↦ (shiftedGaussianRate 1 x : EReal)) '' C)))

/-- The family
`μ_ε = (1 / 2) N(-1, ε) + (1 / 2) N(1, ε)` satisfies the large deviations principle on `ℝ` as
`ε ↓ 0`, with rate function `x ↦ (1 / 2) min ((x + 1)^2, (x - 1)^2)`. -/
theorem gaussianMixture_smallVariance_hasLDP :
    HasLargeDeviationsPrinciple
      (fun ε ↦
        ⟨gaussianMixtureMeasure ε,
          instIsProbabilityMeasureGaussianMixture ε⟩)
      twoWellGaussianRate := by
  -- The proof is organized into the standard LDP fields: lower semicontinuity is already provided
  -- by the good-rate-function instance, and the open/closed bounds were established above.
  refine
    { lowerSemicontinuous :=
        (instIsGoodTwoWellGaussianRate).lowerSemicontinuous
      open_lower_bound := ?_
      closed_upper_bound := ?_ }
  · intro U hU
    -- The open bound is the branchwise lower estimate combined with the two-well minimum formula.
    simpa using gaussianMixture_openLowerBound hU
  · intro C hC
    -- The closed bound is the branchwise upper estimate combined with the same rate comparison.
    simpa using gaussianMixture_closedUpperBound hC

end ProbabilityTheory
