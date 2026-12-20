/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lévy–Khintchin exponents

A real Lévy–Khintchin triple consists of a Gaussian coefficient, a drift, and a
jump measure. A canonical jump measure has no atom at zero and integrates
`min (x ^ 2) 1`. This condition gives σ-finiteness and controls the jump kernel
centered by subtracting the linear term on `|x| < 1`. The resulting exponent is
continuous, and an integrable change of centering is absorbed by a drift correction.

For laws on the nonnegative half-line, the subordinator representation expresses
the negative log-Laplace transform as a drift term plus the integral of the
Laplace jump kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 16 and 24.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology NNReal

noncomputable section

namespace MeasureTheory.ProbabilityMeasure

/-- The negative log-Laplace transform of a probability measure on the nonnegative half-line. -/
@[expose]
def nnrealNegLogLaplace (μ : ProbabilityMeasure NNReal) (t : NNReal) : ℝ :=
  -Real.log (∫ x, Real.exp (-((t : ℝ) * (x : ℝ))) ∂(μ : Measure NNReal))

/-- A subordinator Lévy–Khinchin representation with drift `α` and Lévy measure `ν` on the
nonnegative half-line. The measure has no atom at zero, its truncated first moment is
finite, and the negative log-Laplace transform is the sum of its drift and jump terms. -/
@[expose]
def HasSubordinatorLevyKhinchinRepresentation
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal) : Prop :=
  ν {0} = 0 ∧
    Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν ∧
    ∀ t : NNReal,
      nnrealNegLogLaplace μ t =
        ((α : ℝ) * (t : ℝ)) +
          ∫ x : NNReal, (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν

/-- The primitive data of a real Lévy--Khintchine triple: Gaussian coefficient, drift, and Lévy
measure. -/
structure LevyKhinchinTriple where
  sigma2 : ℝ
  b : ℝ
  ν : Measure ℝ

/-- The triple with drift `b`, zero Gaussian coefficient and zero jump measure. -/
@[expose]
def LevyKhinchinTriple.pureDrift (b : ℝ) : LevyKhinchinTriple := ⟨0, b, 0⟩

/-- A canonical measure on `ℝ` has no atom at `0` and finite integral of
`x ↦ min (x^2, 1)`; for Lévy measures on `ℝ`, these side conditions already imply
σ-finiteness. -/
class IsCanonicalMeasure (ν : Measure ℝ) : Prop where
  measure_singleton_zero : ν ({0} : Set ℝ) = 0
  integrable_sq_min_one : Integrable (fun x : ℝ ↦ min (x ^ (2 : ℕ)) 1) ν

namespace IsCanonicalMeasure

/-- The `n`th positive level set of the truncated second-moment
integrand. -/
@[expose]
def canonicalMeasureCoverSet (n : ℕ) : Set ℝ :=
  {x : ℝ | ((n + 1 : ℝ)⁻¹) < min (x ^ (2 : ℕ)) 1}

/-- Every positive level set of the canonical integrand has finite
measure. -/
lemma canonicalMeasure_levelSet_lt_top {ν : Measure ℝ} (hν : IsCanonicalMeasure ν) {ε : ℝ}
    (hε : 0 < ε) : ν {x : ℝ | ε < min (x ^ (2 : ℕ)) 1} < ⊤ := by
  -- Apply the standard integrable-level-set estimate to the canonical integrand.
  simpa using hν.integrable_sq_min_one.measure_gt_lt_top hε

/-- Every nonzero real belongs to one of the canonical cover sets. -/
lemma mem_canonicalMeasureCover_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ∃ n : ℕ, x ∈ canonicalMeasureCoverSet n := by
  have hx_sq_pos : 0 < x ^ (2 : ℕ) := by
    simpa [pow_two] using sq_pos_of_ne_zero hx
  have hmin_pos : 0 < min (x ^ (2 : ℕ)) 1 := by
    exact lt_min hx_sq_pos zero_lt_one
  -- Use the Archimedean reciprocal estimate at the positive value `min (x^2) 1`.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hmin_pos
  refine ⟨n, ?_⟩
  dsimp [canonicalMeasureCoverSet]
  simpa [one_div] using hn

/-- The singleton `{0}` together with the canonical cover sets spans
`ℝ`. -/
lemma canonicalMeasureCover_spanning :
    ({0} : Set ℝ) ∪ ⋃ n : ℕ, canonicalMeasureCoverSet n = Set.univ := by
  ext x
  constructor
  · -- Any point in the displayed union is, tautologically, a real number.
    intro _
    simp
  · -- Split off the origin, then cover every nonzero point by a positive level set.
    intro _
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨n, hn⟩ := mem_canonicalMeasureCover_of_ne_zero hx
      exact Or.inr <| Set.mem_iUnion.2 ⟨n, hn⟩

/-- For a canonical measure on `ℝ`, σ-finiteness is a derived consequence of the no-atom and
truncated-second-moment conditions. -/
theorem sigmaFinite {ν : Measure ℝ} (hν : IsCanonicalMeasure ν) : SigmaFinite ν := by
  let cover : Set (Set ℝ) :=
    Set.insert ({0} : Set ℝ) (Set.range canonicalMeasureCoverSet)
  have hcount : cover.Countable := by
    -- The cover is the singleton `{0}` plus a countable range indexed by `ℕ`.
    exact (Set.countable_range canonicalMeasureCoverSet).insert ({0} : Set ℝ)
  have hfinite : ∀ s ∈ cover, ν s < ⊤ := by
    intro s hs
    dsimp [cover] at hs
    rcases hs with rfl | hs
    · -- The singleton `{0}` has measure zero by the canonical-measure hypothesis.
      simp [hν.measure_singleton_zero]
    · rcases hs with ⟨n, rfl⟩
      -- Each level set has finite measure because the defining integrand is integrable.
      exact canonicalMeasure_levelSet_lt_top hν (by positivity)
  have hcover : ⋃₀ cover = Set.univ := by
    -- Witness each real either by `{0}` or by one canonical positive level set.
    ext x
    constructor
    · intro _
      simp
    · intro _
      by_cases hx : x = 0
      · refine Set.mem_sUnion.2 ?_
        refine ⟨({0} : Set ℝ), ?_, by simp [hx]⟩
        dsimp [cover]
        exact Or.inl rfl
      · obtain ⟨n, hn⟩ := mem_canonicalMeasureCover_of_ne_zero hx
        refine Set.mem_sUnion.2 ?_
        refine ⟨canonicalMeasureCoverSet n, ?_, hn⟩
        dsimp [cover]
        exact Or.inr ⟨n, rfl⟩
  exact Measure.sigmaFinite_of_countable hcount hfinite hcover

/-- A canonical measure is σ-finite. -/
instance instSigmaFinite (ν : Measure ℝ) [hν : IsCanonicalMeasure ν] : SigmaFinite ν :=
  hν.sigmaFinite

end IsCanonicalMeasure

/-- The zero measure on `ℝ` is canonical. -/
instance IsCanonicalMeasure.instZero : IsCanonicalMeasure (0 : Measure ℝ) where
  -- The zero measure gives no mass to any singleton.
  measure_singleton_zero := by
    simp
  -- Every function is integrable against the zero measure.
  integrable_sq_min_one := by
    -- Use the zero-measure integrability theorem in its current argument order.
    exact
      (integrable_zero_measure :
        Integrable (fun x : ℝ ↦ min (x ^ (2 : ℕ)) 1) (0 : Measure ℝ))

/-- A Gaussian coefficient and jump measure are canonical when the coefficient is nonnegative
and the measure is canonical. -/
class IsCanonicalLevyParameters (sigma2 : semiOutParam ℝ) (ν : Measure ℝ) : Prop where
  sigma2_nonneg : 0 ≤ sigma2
  isCanonicalMeasure : IsCanonicalMeasure ν

attribute [instance] IsCanonicalLevyParameters.isCanonicalMeasure

/-- The zero Gaussian coefficient and zero jump measure are canonical. -/
instance IsCanonicalLevyParameters.instZero : IsCanonicalLevyParameters 0 0 where
  sigma2_nonneg := le_rfl
  isCanonicalMeasure := IsCanonicalMeasure.instZero

/-- A canonical triple has a nonnegative Gaussian coefficient, arbitrary drift and a canonical
jump measure. -/
abbrev IsCanonicalTriple (τ : LevyKhinchinTriple) : Prop :=
  IsCanonicalLevyParameters τ.sigma2 τ.ν

/-- The Gaussian coefficient of a canonical triple is nonnegative. -/
theorem IsCanonicalTriple.sigma2_nonneg {τ : LevyKhinchinTriple} (hτ : IsCanonicalTriple τ) :
    0 ≤ τ.sigma2 := IsCanonicalLevyParameters.sigma2_nonneg (self := hτ)

/-- The jump measure of a canonical triple is canonical. -/
theorem IsCanonicalTriple.isCanonicalMeasure {τ : LevyKhinchinTriple} (hτ : IsCanonicalTriple τ) :
    IsCanonicalMeasure τ.ν := IsCanonicalLevyParameters.isCanonicalMeasure (self := hτ)

/-- Any triple with zero Gaussian coefficient and zero jump measure is canonical. -/
theorem isCanonicalTriple_pureDrift (b : ℝ) :
    IsCanonicalTriple { sigma2 := 0, b := b, ν := 0 } :=
  IsCanonicalLevyParameters.instZero

/-- The canonical truncation function `x ↦ x 𝟙_{|x| < 1}` used in the real Lévy--Khinchin
formula. -/
@[expose]
def levyKhinchinCanonicalCentering (x : ℝ) : ℝ :=
  if |x| < 1 then x else 0

/-- The canonical truncation function is measurable. -/
lemma measurable_levyKhinchinCanonicalCentering :
    Measurable levyKhinchinCanonicalCentering := by
  -- Proof comment: `levyKhinchinCanonicalCentering` is a piecewise combination of the identity
  -- and the zero function across the measurable set `{x | |x| < 1}`.
  unfold levyKhinchinCanonicalCentering
  exact Measurable.ite (measurableSet_lt continuous_id.abs.measurable measurable_const)
    measurable_id measurable_const

/-- The centered Lévy--Khinchin jump kernel at frequency `t`. -/
@[expose]
def levyKhinchinJumpKernel (t : ℝ) : ℝ → ℂ :=
  fun x ↦
    Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
      (((t * levyKhinchinCanonicalCentering x : ℝ) : ℂ) * Complex.I)

/-- The canonical jump kernel is measurable. -/
lemma measurable_levyKhinchinJumpKernel (t : ℝ) :
    Measurable (levyKhinchinJumpKernel t) := by
  -- Proof comment: once the centering cutoff is packaged as a measurable map, measurability of
  -- the oscillatory kernel is routine.
  have hExp :
      Measurable (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hCenter :
      Measurable
        (fun x : ℝ ↦ (((t * levyKhinchinCanonicalCentering x : ℝ) : ℂ) * Complex.I)) := by
    exact
      (Complex.measurable_ofReal.comp
        (measurable_const.mul measurable_levyKhinchinCanonicalCentering)).mul_const Complex.I
  exact (hExp.sub measurable_const).sub hCenter

/-- The Lévy--Khinchin exponent written with an arbitrary centering function `f`. -/
@[expose]
def levyKhinchinExponentWithCentering (σ2 b : ℝ) (ν : Measure ℝ) (f : ℝ → ℝ) : ℝ → ℂ :=
  fun t ↦
    (((-(σ2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
      (((b * t : ℝ) : ℂ) * Complex.I) +
      ∫ x : ℝ,
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
          (((t * f x : ℝ) : ℂ) * Complex.I)) ∂ν

/-- The Lévy--Khinchin exponent associated with a triple `(σ², b, ν)`. -/
@[expose]
def levyKhinchinExponent (τ : LevyKhinchinTriple) : ℝ → ℂ :=
  levyKhinchinExponentWithCentering τ.sigma2 τ.b τ.ν levyKhinchinCanonicalCentering

/-- A triple gives a Lévy--Khinchin representation of `μ` when it is canonical and the
characteristic function of `μ` is the exponential of its Lévy--Khinchin exponent. -/
@[expose]
def HasLevyKhinchinRepresentation
    (μ : ProbabilityMeasure ℝ) (τ : LevyKhinchinTriple) : Prop :=
  IsCanonicalTriple τ ∧
    ∀ t : ℝ, charFun μ t = Complex.exp (levyKhinchinExponent τ t)

namespace HasLevyKhinchinRepresentation

/-- A Lévy--Khinchin representation is, in particular, canonical. -/
theorem isCanonicalTriple
    {μ : ProbabilityMeasure ℝ} {τ : LevyKhinchinTriple}
    (hτ : HasLevyKhinchinRepresentation μ τ) :
    IsCanonicalTriple τ :=
  hτ.1

/-- A Lévy--Khinchin representation identifies the characteristic function with the exponential of
the associated exponent. -/
theorem charFun_eq_exp
    {μ : ProbabilityMeasure ℝ} {τ : LevyKhinchinTriple}
    (hτ : HasLevyKhinchinRepresentation μ τ) (t : ℝ) :
    charFun μ t = Complex.exp (levyKhinchinExponent τ t) :=
  hτ.2 t

end HasLevyKhinchinRepresentation

/-- Finite nat-scaling preserves canonicality of a Lévy measure on `ℝ`. -/
lemma isCanonicalMeasure_nsmul {ν : Measure ℝ} (n : ℕ) (hν : IsCanonicalMeasure ν) :
    IsCanonicalMeasure ((n : ℕ) • ν) := by
  rw [← Nat.cast_smul_eq_nsmul ENNReal n ν]
  refine ⟨?_, hν.integrable_sq_min_one.smul_measure (by simp)⟩
  rw [Measure.smul_apply, hν.measure_singleton_zero, smul_zero]

/-- Natural multiples of a canonical Lévy measure on `ℝ` are canonical. -/
instance IsCanonicalMeasure.instNSMul (n : ℕ) (ν : Measure ℝ) [hν : IsCanonicalMeasure ν] :
    IsCanonicalMeasure (n • ν) :=
  isCanonicalMeasure_nsmul n hν

/-- Inside the unit ball the canonical truncated second moment is just
`x²`. -/
private lemma sqMinOne_eq_sq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    min (x ^ (2 : ℕ)) 1 = x ^ (2 : ℕ) := by
  -- Proof comment: inside the unit ball the truncation `min (x^2) 1` does not cut anything off.
  refine min_eq_left ?_
  exact le_of_lt ((sq_lt_one_iff_abs_lt_one x).2 hx)

/-- Outside the unit ball the canonical truncated second moment is `1`. -/
private lemma sqMinOne_eq_one_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    min (x ^ (2 : ℕ)) 1 = 1 := by
  -- Proof comment: once `|x| ≥ 1`, the truncation saturates at `1`.
  refine min_eq_right ?_
  have hxSq : 1 ≤ |x| * |x| := by
    nlinarith
  simpa [pow_two, sq_abs] using hxSq

/-- The quadratic term `|t * x|²` factors as `|t|² x²`. -/
private lemma abs_mul_sq (t x : ℝ) :
    |t * x| ^ (2 : ℕ) = |t| ^ (2 : ℕ) * x ^ (2 : ℕ) := by
  -- Proof comment: take absolute values first, then expand the square of the product.
  rw [abs_mul, mul_pow, sq_abs, sq_abs]

/-- When `|t * x| > 1`, the crude bound `2 + |t * x|` is still controlled
by `3 |t * x|²`. -/
private lemma two_add_abs_mul_le_three_abs_mul_sq {t x : ℝ} (hlarge : 1 < |t * x|) :
    2 + |t * x| ≤ 3 * |t * x| ^ (2 : ℕ) := by
  -- Proof comment: if `|t * x| > 1`, then both `2` and `|t * x|` are bounded by multiples of
  -- `|t * x|²`.
  nlinarith [le_of_lt hlarge, sq_nonneg (|t * x|)]

/-- The oscillatory term `exp (i t x) - 1` is uniformly bounded by `2`. -/
private lemma norm_exp_sub_one_mul_I_le_two (t x : ℝ) :
    ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
  -- Proof comment: `exp (i y)` lies on the unit circle, so subtracting `1` has norm at most `2`.
  calc
    ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by
          rw [Complex.norm_exp_ofReal_mul_I]
          simp
    _ = 2 := by norm_num

/-- The oscillatory remainder is bounded by `2 + |t * x|`. -/
private lemma norm_exp_sub_one_sub_id_mul_I_le_two_add_abs_mul (t x : ℝ) :
    ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
        (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
      2 + |t * x| := by
  -- Proof comment: use the triangle inequality and the basic bounds for `exp (i y) - 1` and
  -- `‖y I‖`.
  calc
    ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
        (((t * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ +
            ‖(((t * x : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ 2 + |t * x| := by
      gcongr
      · exact norm_exp_sub_one_mul_I_le_two t x
      · simp [Complex.norm_I, Real.norm_eq_abs]

/-- The two truncation functions occurring in the affine drift correction
are controlled by the canonical integrand `x ↦ min (x^2) 1`. -/
private lemma abs_affineCenteringDifference_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |(if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)| ≤
      max a (1 / a) * min (x ^ (2 : ℕ)) 1 := by
  by_cases hxSmall : |x| < 1 / a
  · by_cases hxUnit : |x| < 1
    · -- Proof comment: both truncations agree on the common small-ball region.
      have hnonneg : 0 ≤ max a (1 / a) * min (x ^ (2 : ℕ)) 1 := by
        positivity
      have hsmall : |x| < a⁻¹ := by simpa [one_div] using hxSmall
      simpa [hsmall, hxUnit] using hnonneg
    · -- Proof comment: on `1 ≤ |x| < 1 / a`, only the scaled cutoff survives, so `min (x^2) 1`
      -- is `1`.
      have hxLarge : 1 ≤ |x| := le_of_not_gt hxUnit
      have hmax : 1 / a ≤ max a (1 / a) := le_max_right _ _
      calc
        |(if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)|
            = |x| := by
                have hsmall : |x| < a⁻¹ := by simpa [one_div] using hxSmall
                simp [hsmall, hxUnit]
        _ ≤ 1 / a := le_of_lt hxSmall
        _ ≤ max a (1 / a) := hmax
        _ = max a (1 / a) * min (x ^ (2 : ℕ)) 1 := by
              rw [sqMinOne_eq_one_of_one_le_abs hxLarge, mul_one]
  · by_cases hxUnit : |x| < 1
    · -- Proof comment: on `1 / a ≤ |x| < 1`, only the canonical cutoff survives.
      have hxLower : 1 / a ≤ |x| := le_of_not_gt hxSmall
      have hmul : 1 ≤ a * |x| := by
        have := mul_le_mul_of_nonneg_left hxLower ha.le
        simpa [ha.ne', mul_comm, mul_left_comm, mul_assoc] using this
      have hxabs : |x| ≤ a * x ^ (2 : ℕ) := by
        have := mul_le_mul_of_nonneg_right hmul (abs_nonneg x)
        simpa [pow_two, sq_abs, mul_comm, mul_left_comm, mul_assoc] using this
      calc
        |(if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)|
            = |x| := by
                have hsmall : ¬ |x| < a⁻¹ := by simpa [one_div] using hxSmall
                simp [hsmall, hxUnit]
        _ ≤ a * x ^ (2 : ℕ) := hxabs
        _ ≤ max a (1 / a) * x ^ (2 : ℕ) := by
              gcongr
              exact le_max_left _ _
        _ = max a (1 / a) * min (x ^ (2 : ℕ)) 1 := by
              rw [sqMinOne_eq_sq_of_abs_lt_one hxUnit]
    · -- Proof comment: outside both cutoffs the difference vanishes.
      have hnonneg : 0 ≤ max a (1 / a) * min (x ^ (2 : ℕ)) 1 := by
        positivity
      have hsmall : ¬ |x| < a⁻¹ := by simpa [one_div] using hxSmall
      simpa [hsmall, hxUnit] using hnonneg

/-- For `a > 0`, the difference of the cutoffs at radii `1 / a` and `1` is integrable
against a canonical Lévy measure. -/
lemma integrable_affineCenteringDifference {ν : Measure ℝ} {a : ℝ}
    (ha : 0 < a) (hν : IsCanonicalMeasure ν) :
    Integrable
      (fun x : ℝ ↦ (if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ν := by
  have hbound :
      Integrable (fun x : ℝ ↦ max a (1 / a) * min (x ^ (2 : ℕ)) 1) ν := by
    -- Proof comment: the canonical truncated second moment remains integrable after multiplying
    -- by the constant `max a (1 / a)`.
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      hν.integrable_sq_min_one.const_mul (max a (1 / a))
  have hmeas :
      Measurable
        (fun x : ℝ ↦ (if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) := by
    -- Proof comment: both cutoff functions are measurable piecewise combinations of `id` and `0`.
    classical
    refine
      (Measurable.piecewise
        (s := {x : ℝ | |x| < 1 / a})
        (measurableSet_lt continuous_id.abs.measurable measurable_const)
        measurable_id
        measurable_const).sub ?_
    exact
      Measurable.piecewise
        (s := {x : ℝ | |x| < 1})
        (measurableSet_lt continuous_id.abs.measurable measurable_const)
        measurable_id
        measurable_const
  refine Integrable.mono' hbound hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x ↦ by
    simpa using abs_affineCenteringDifference_le ha x)

/-- Pushing a canonical Lévy measure forward by multiplication with a
positive scalar keeps it canonical. -/
lemma isCanonicalMeasure_map_mul {ν : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hν : IsCanonicalMeasure ν) :
    IsCanonicalMeasure (Measure.map (fun x : ℝ ↦ a * x) ν) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a (ne_of_gt ha)).toMeasurableEquiv
  have hbound :
      Integrable (fun x : ℝ ↦ min (((a * x) ^ (2 : ℕ))) 1) ν := by
    have hmajor :
        ∀ x : ℝ,
          min ((a * x) ^ (2 : ℕ)) 1 ≤
            max (a ^ (2 : ℕ)) 1 * min (x ^ (2 : ℕ)) 1 := by
      intro x
      by_cases hx : |x| < 1
      · have hxSq : min (x ^ (2 : ℕ)) 1 = x ^ (2 : ℕ) :=
          sqMinOne_eq_sq_of_abs_lt_one hx
        calc
          min ((a * x) ^ (2 : ℕ)) 1 ≤ (a * x) ^ (2 : ℕ) := min_le_left _ _
          _ = a ^ (2 : ℕ) * x ^ (2 : ℕ) := by rw [mul_pow]
          _ ≤ max (a ^ (2 : ℕ)) 1 * x ^ (2 : ℕ) := by
                gcongr
                exact le_max_left _ _
          _ = max (a ^ (2 : ℕ)) 1 * min (x ^ (2 : ℕ)) 1 := by rw [hxSq]
      · have hxLarge : 1 ≤ |x| := le_of_not_gt hx
        calc
          min ((a * x) ^ (2 : ℕ)) 1 ≤ 1 := min_le_right _ _
          _ ≤ max (a ^ (2 : ℕ)) 1 := le_max_right _ _
          _ = max (a ^ (2 : ℕ)) 1 * min (x ^ (2 : ℕ)) 1 := by
                rw [sqMinOne_eq_one_of_one_le_abs hxLarge, mul_one]
    have hmeas : Measurable (fun x : ℝ ↦ min (((a * x) ^ (2 : ℕ))) 1) := by
      fun_prop
    have hdom :
        Integrable (fun x : ℝ ↦ max (a ^ (2 : ℕ)) 1 * min (x ^ (2 : ℕ)) 1) ν := by
      -- Proof comment: the scaled truncated second moment is dominated by a constant multiple of
      -- the canonical one.
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        hν.integrable_sq_min_one.const_mul (max (a ^ (2 : ℕ)) 1)
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    · -- Proof comment: the scaled truncated second moment is dominated by a constant multiple of
      -- the canonical one.
      exact Filter.Eventually.of_forall (fun x ↦ by
        have hnonneg : 0 ≤ min ((a * x) ^ (2 : ℕ)) 1 := by
          positivity
        simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hmajor x)
  refine ⟨?_, ?_⟩
  · -- Proof comment: positive scaling fixes the origin and therefore preserves the missing atom
    -- at `{0}`.
    have hpre : (fun x : ℝ ↦ a * x) ⁻¹' ({0} : Set ℝ) = ({0} : Set ℝ) := by
      ext x
      simp [ha.ne']
    simpa [hpre, hν.measure_singleton_zero] using
      (Measure.map_apply
        (μ := ν)
        (f := fun x : ℝ ↦ a * x)
        (s := ({0} : Set ℝ))
        (measurable_const.mul measurable_id)
        (measurableSet_singleton (0 : ℝ)))
  · -- Proof comment: transport the canonical truncated second moment through the measurable
    -- equivalence `x ↦ a * x`.
    simpa [e, Function.comp_def] using
      (integrable_map_equiv e (fun x : ℝ ↦ min (x ^ (2 : ℕ)) 1)).2 hbound

/-- At frequency `t`, the norm of the canonical Lévy--Khinchin jump kernel is bounded
by the truncated second moment integrand times `max (3 * |t| ^ 2) 2`. -/
lemma norm_levyKhinchinJumpKernel_le (t x : ℝ) :
    ‖levyKhinchinJumpKernel t x‖ ≤
      max (3 * |t| ^ (2 : ℕ)) 2 * min (x ^ (2 : ℕ)) 1 := by
  by_cases hx : |x| < 1
  · by_cases htx : |t * x| ≤ 1
    · -- Proof comment: on the canonical small-jump region we use the quadratic remainder bound.
      have hquad :
          ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
              (((t * x : ℝ) : ℂ) * Complex.I)‖ ≤
            |t * x| ^ (2 : ℕ) := by
        simpa [Real.norm_eq_abs] using
          Complex.norm_exp_sub_one_sub_id_le (x := (((t * x : ℝ) : ℂ) * Complex.I)) (by
            simpa [Complex.norm_mul, Complex.norm_I, Real.norm_eq_abs] using htx)
      calc
        ‖levyKhinchinJumpKernel t x‖
            = ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
                (((t * x : ℝ) : ℂ) * Complex.I)‖ := by
                  simp [levyKhinchinJumpKernel, levyKhinchinCanonicalCentering, hx]
        _ ≤ |t * x| ^ (2 : ℕ) := hquad
        _ = |t| ^ (2 : ℕ) * x ^ (2 : ℕ) := abs_mul_sq t x
        _ ≤ 3 * |t| ^ (2 : ℕ) * x ^ (2 : ℕ) := by
              nlinarith [sq_nonneg (|t|), sq_nonneg x]
        _ ≤ max (3 * |t| ^ (2 : ℕ)) 2 * x ^ (2 : ℕ) := by
              gcongr
              exact le_max_left _ _
        _ = max (3 * |t| ^ (2 : ℕ)) 2 * min (x ^ (2 : ℕ)) 1 := by
              rw [sqMinOne_eq_sq_of_abs_lt_one hx]
    · -- Proof comment: if `|t * x| > 1`, the quadratic remainder still dominates after a crude
      -- bound.
      have hlarge : 1 < |t * x| := lt_of_not_ge htx
      calc
        ‖levyKhinchinJumpKernel t x‖
            = ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
                (((t * x : ℝ) : ℂ) * Complex.I)‖ := by
                  simp [levyKhinchinJumpKernel, levyKhinchinCanonicalCentering, hx]
        _ ≤ 2 + |t * x| := norm_exp_sub_one_sub_id_mul_I_le_two_add_abs_mul t x
        _ ≤ 3 * |t * x| ^ (2 : ℕ) := two_add_abs_mul_le_three_abs_mul_sq hlarge
        _ = 3 * (|t| ^ (2 : ℕ) * x ^ (2 : ℕ)) := by rw [abs_mul_sq]
        _ = 3 * |t| ^ (2 : ℕ) * x ^ (2 : ℕ) := by ring
        _ ≤ max (3 * |t| ^ (2 : ℕ)) 2 * x ^ (2 : ℕ) := by
              gcongr
              exact le_max_left _ _
        _ = max (3 * |t| ^ (2 : ℕ)) 2 * min (x ^ (2 : ℕ)) 1 := by
              rw [sqMinOne_eq_sq_of_abs_lt_one hx]
  · -- Proof comment: outside the unit ball the canonical centering vanishes, so the kernel is
    -- bounded by the universal `2` bound for `exp (i t x) - 1`.
    have hxLarge : 1 ≤ |x| := le_of_not_gt hx
    calc
      ‖levyKhinchinJumpKernel t x‖
          = ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1‖ := by
              simp [levyKhinchinJumpKernel, levyKhinchinCanonicalCentering, hx]
      _ ≤ 2 := norm_exp_sub_one_mul_I_le_two t x
      _ ≤ max (3 * |t| ^ (2 : ℕ)) 2 := le_max_right _ _
      _ = max (3 * |t| ^ (2 : ℕ)) 2 * min (x ^ (2 : ℕ)) 1 := by
            rw [sqMinOne_eq_one_of_one_le_abs hxLarge, mul_one]

/-- The canonical Lévy--Khinchin kernel is integrable against a canonical
Lévy measure. -/
lemma integrable_levyKhinchinCanonicalKernel {ν : Measure ℝ}
    (hν : IsCanonicalMeasure ν) (t : ℝ) :
    Integrable (levyKhinchinJumpKernel t) ν := by
  have hbound :
      Integrable (fun x : ℝ ↦ max (3 * |t| ^ (2 : ℕ)) 2 * min (x ^ (2 : ℕ)) 1) ν := by
    -- Proof comment: the dominating function is just a constant multiple of `min (x^2) 1`.
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      hν.integrable_sq_min_one.const_mul (max (3 * |t| ^ (2 : ℕ)) 2)
  refine Integrable.mono' hbound (measurable_levyKhinchinJumpKernel t).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x ↦ norm_levyKhinchinJumpKernel_le t x)

/-- The real-valued drift correction can be moved through the complex
Bochner integral as a scalar multiple of `Complex.I`. -/
private lemma integral_ofReal_mul_I {ν : Measure ℝ} (g : ℝ → ℝ) (t : ℝ) :
    ∫ x : ℝ, Complex.I * (((t * g x : ℝ) : ℂ)) ∂ν =
      Complex.I * (((t * ∫ x : ℝ, g x ∂ν : ℝ) : ℂ)) := by
  -- Proof comment: first pull the constant `I` through the integral, then reduce the complex
  -- integral to the real one.
  calc
    ∫ x : ℝ, Complex.I * (((t * g x : ℝ) : ℂ)) ∂ν
        = Complex.I * (∫ x : ℝ, ((t * g x : ℝ) : ℂ) ∂ν) := by
            simpa using
              (integral_const_mul (μ := ν) Complex.I
                (fun x : ℝ ↦ ((t * g x : ℝ) : ℂ)))
    _ = Complex.I * (((∫ x : ℝ, t * g x ∂ν : ℝ) : ℂ)) := by
          rw [integral_complex_ofReal]
    _ = Complex.I * (((t * ∫ x : ℝ, g x ∂ν : ℝ) : ℂ)) := by
          exact
            congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ))
              (by simpa using (integral_const_mul (μ := ν) t g))

/-- Changing the centering function changes the Lévy--Khinchin kernel by
the corresponding linear drift term. -/
private lemma levyKhinchinKernel_sub_drift
    (t : ℝ) (f_new : ℝ → ℝ) (x : ℝ) :
    Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - (((t * f_new x : ℝ) : ℂ) * Complex.I) =
      levyKhinchinJumpKernel t x -
        Complex.I * (((t * (f_new x - levyKhinchinCanonicalCentering x) : ℝ) : ℂ)) := by
  -- Proof comment: separate the new centering term into the canonical cutoff plus the drift
  -- correction, then regroup linearly.
  simp [levyKhinchinJumpKernel, sub_eq_add_neg, mul_add, mul_comm]

/-- For a canonical Lévy measure `ν`, replacing the canonical centering by `f_new` with
integrable cutoff difference preserves the exponent when the drift is increased by the integral
of `f_new - levyKhinchinCanonicalCentering` against `ν`. -/
lemma levyKhinchinExponentWithCentering_changeCentering
    (σ2 b : ℝ) (ν : Measure ℝ) (hν : IsCanonicalMeasure ν) (f_new : ℝ → ℝ)
    (hfg : Integrable (fun x : ℝ ↦ f_new x - levyKhinchinCanonicalCentering x) ν) :
    levyKhinchinExponentWithCentering
        σ2 (b + ∫ x, (f_new x - levyKhinchinCanonicalCentering x) ∂ ν) ν f_new =
      levyKhinchinExponentWithCentering σ2 b ν levyKhinchinCanonicalCentering := by
  ext t
  let g : ℝ → ℝ := fun x ↦ f_new x - levyKhinchinCanonicalCentering x
  let kernel : ℝ → ℂ := levyKhinchinJumpKernel t
  let drift : ℝ → ℂ := fun x ↦ Complex.I * (((t * g x : ℝ) : ℂ))
  have hkernel : Integrable kernel ν := by
    -- Proof comment: the canonical kernel is integrable by the domination lemma proved above.
    simpa [kernel] using integrable_levyKhinchinCanonicalKernel hν t
  have hdrift : Integrable drift ν := by
    -- Proof comment: the centering correction stays integrable after multiplying by the fixed
    -- complex scalar `I`.
    simpa [drift, g] using ((hfg.const_mul t).ofReal.const_mul Complex.I)
  have hintegral :
      ∫ x : ℝ,
          (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
            (((t * f_new x : ℝ) : ℂ) * Complex.I)) ∂ν
        =
          ∫ x : ℝ, kernel x ∂ν - ∫ x : ℝ, drift x ∂ν := by
    calc
      ∫ x : ℝ,
          (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
            (((t * f_new x : ℝ) : ℂ) * Complex.I)) ∂ν
          =
            ∫ x : ℝ, (kernel x - drift x) ∂ν := by
              apply integral_congr_ae
              filter_upwards with x
              simpa [kernel, drift, g] using levyKhinchinKernel_sub_drift t f_new x
      _ = ∫ x : ℝ, kernel x ∂ν - ∫ x : ℝ, drift x ∂ν := by
            rw [integral_sub hkernel hdrift]
  -- Proof comment: evaluate pointwise in `t`, rewrite the integral difference, and then cancel
  -- the drift correction against the shifted `b` term.
  simp only [levyKhinchinExponentWithCentering]
  rw [hintegral, integral_ofReal_mul_I g t]
  let A : ℝ := ∫ x : ℝ, f_new x - levyKhinchinCanonicalCentering x ∂ν
  change
      (((-(σ2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
          ((((b + A) * t : ℝ) : ℂ) * Complex.I) +
          (∫ x : ℝ, kernel x ∂ν - Complex.I * (((t * A : ℝ) : ℂ)))
        =
      (((-(σ2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
          (((b * t : ℝ) : ℂ) * Complex.I) +
          ∫ x : ℝ, kernel x ∂ν
  have hcancel :
      ((((b + A) * t : ℝ) : ℂ) * Complex.I) - Complex.I * (((t * A : ℝ) : ℂ)) =
        (((b * t : ℝ) : ℂ) * Complex.I) := by
    have hreal : (b + A) * t - t * A = b * t := by
      ring
    calc
      ((((b + A) * t : ℝ) : ℂ) * Complex.I) - Complex.I * (((t * A : ℝ) : ℂ))
          = ((((b + A) * t : ℝ) : ℂ) * Complex.I) - (((t * A : ℝ) : ℂ) * Complex.I) := by
              congr 1
              rw [mul_comm]
      _ = (((((b + A) * t : ℝ) : ℂ) - (((t * A : ℝ) : ℂ))) * Complex.I) := by
            rw [← sub_mul]
      _ = (((((b + A) * t : ℝ) - t * A : ℝ) : ℂ)) * Complex.I := by
            norm_num
      _ = (((b * t : ℝ) : ℂ) * Complex.I) := by
            exact congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
  calc
    (((-(σ2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
        ((((b + A) * t : ℝ) : ℂ) * Complex.I) +
        (∫ x : ℝ, kernel x ∂ν - Complex.I * (((t * A : ℝ) : ℂ)))
        =
      (((-(σ2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
        (((((b + A) * t : ℝ) : ℂ) * Complex.I) - Complex.I * (((t * A : ℝ) : ℂ))) +
        ∫ x : ℝ, kernel x ∂ν := by
          ring
    _ = (((-(σ2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
          (((b * t : ℝ) : ℂ) * Complex.I) +
          ∫ x : ℝ, kernel x ∂ν := by
            rw [hcancel]

/-- Every Lévy--Khintchin exponent vanishes at the origin. -/
lemma levyKhinchinExponent_zero (τ : LevyKhinchinTriple) :
    levyKhinchinExponent τ 0 = 0 := by
  -- Proof comment: the quadratic, linear, and jump terms all vanish at frequency `0`.
  simp [levyKhinchinExponent, levyKhinchinExponentWithCentering]

/-- For each jump size, the canonical jump kernel is continuous in frequency. -/
private lemma continuous_levyKhinchinJumpKernel_freq (x : ℝ) :
    Continuous (fun t : ℝ ↦ levyKhinchinJumpKernel t x) := by
  -- Proof comment: for fixed `x`, the kernel is an explicit combination of continuous scalar and
  -- exponential functions of `t`.
  unfold levyKhinchinJumpKernel
  fun_prop

/-- The Lévy–Khintchine exponent of a canonical triple is continuous in frequency. -/
lemma continuous_levyKhinchinExponent
    {τ : LevyKhinchinTriple} (hτ : IsCanonicalTriple τ) :
    Continuous (levyKhinchinExponent τ) := by
  refine continuous_iff_continuousAt.2 ?_
  intro t₀
  let M : ℝ := max (3 * (|t₀| + 1) ^ (2 : ℕ)) 2
  have hτMeasure : IsCanonicalMeasure τ.ν := hτ.isCanonicalMeasure
  have hboundInt :
      Integrable (fun x : ℝ ↦ M * min (x ^ (2 : ℕ)) 1) τ.ν := by
    -- Proof comment: on a unit neighborhood of `t₀`, one fixed quadratic bound controls all
    -- nearby jump kernels.
    simpa [M, mul_comm, mul_left_comm, mul_assoc] using
      hτMeasure.integrable_sq_min_one.const_mul M
  have hkernel :
      ContinuousAt (fun t : ℝ ↦ ∫ x : ℝ, levyKhinchinJumpKernel t x ∂τ.ν) t₀ := by
    have hmeas :
        ∀ᶠ t : ℝ in 𝓝 t₀,
          AEStronglyMeasurable (levyKhinchinJumpKernel t) τ.ν := by
      exact Filter.Eventually.of_forall fun t ↦
        (measurable_levyKhinchinJumpKernel t).aestronglyMeasurable
    have hbound :
        ∀ᶠ t : ℝ in 𝓝 t₀, ∀ᵐ x ∂τ.ν,
          ‖levyKhinchinJumpKernel t x‖ ≤ M * min (x ^ (2 : ℕ)) 1 := by
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      have ht_dist : |t - t₀| < 1 := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using ht
      have ht_abs : |t| ≤ |t₀| + 1 := by
        have htriangle : abs (|t| - |t₀|) ≤ |t - t₀| := abs_abs_sub_abs_le_abs_sub _ _
        rcases abs_le.mp htriangle with ⟨hneg, hpos⟩
        linarith
      have hM :
          max (3 * |t| ^ (2 : ℕ)) 2 ≤ M := by
        dsimp [M]
        have hsq : |t| ^ (2 : ℕ) ≤ (|t₀| + 1) ^ (2 : ℕ) := by
          nlinarith [ht_abs, abs_nonneg t, show 0 ≤ |t₀| + 1 by positivity]
        exact max_le_max (by gcongr) le_rfl
      filter_upwards with x
      exact (norm_levyKhinchinJumpKernel_le t x).trans <|
        mul_le_mul_of_nonneg_right hM (by positivity)
    have hlim :
        ∀ᵐ x ∂τ.ν,
          Tendsto (fun t : ℝ ↦ levyKhinchinJumpKernel t x) (𝓝 t₀)
            (𝓝 (levyKhinchinJumpKernel t₀ x)) := by
      filter_upwards with x
      exact (continuous_levyKhinchinJumpKernel_freq x).continuousAt.tendsto
    have htendsto :
        Tendsto (fun t : ℝ ↦ ∫ x : ℝ, levyKhinchinJumpKernel t x ∂τ.ν)
          (𝓝 t₀) (𝓝 (∫ x : ℝ, levyKhinchinJumpKernel t₀ x ∂τ.ν)) := by
      exact
        tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ M * min (x ^ (2 : ℕ)) 1) hmeas hbound hboundInt hlim
    simpa [ContinuousAt] using htendsto
  have hpoly :
      ContinuousAt
        (fun t : ℝ ↦
          (((-(τ.sigma2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
            (((τ.b * t : ℝ) : ℂ) * Complex.I)) t₀ := by
    -- Proof comment: the Gaussian and drift contributions are explicit polynomial functions of
    -- the frequency variable.
    have hQuad :
        Continuous
          (fun t : ℝ ↦ (((-(τ.sigma2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ))) := by
      continuity
    have hDrift :
        Continuous
          (fun t : ℝ ↦ (((τ.b * t : ℝ) : ℂ) * Complex.I)) := by
      continuity
    exact hQuad.continuousAt.add hDrift.continuousAt
  -- Proof comment: continuity of the full exponent is the sum of the explicit polynomial part and
  -- the dominated-convergence continuity of the jump integral.
  have hsum :
      ContinuousAt
        (fun t : ℝ ↦
          (((-(τ.sigma2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
            (((τ.b * t : ℝ) : ℂ) * Complex.I) +
            ∫ x : ℝ, levyKhinchinJumpKernel t x ∂τ.ν) t₀ := by
    exact hpoly.add hkernel
  change ContinuousAt
    (fun t : ℝ ↦ levyKhinchinExponentWithCentering
      τ.sigma2 τ.b τ.ν levyKhinchinCanonicalCentering t) t₀
  exact hsum

end MeasureTheory.ProbabilityMeasure
