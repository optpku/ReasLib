module

/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Probability.Distributions.Gaussian
public import ReasLib.Probability.LargeDeviations.RateFunction
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.LiminfLimsup
import ReasLib.Probability.Distributions.Gaussian.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

end ProbabilityTheory
