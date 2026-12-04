/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Distributions.LevyKhinchin
public import ReasLib.MeasureTheory.Function.Affine
public import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction

import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Transformations of Lévy–Khinchin triples

A positive integer convolution power multiplies all three components of
the triple by that integer. Under the affine map `x ↦ a * x + d` with
`a > 0`, the Gaussian coefficient is multiplied by `a²` and the jump
measure is pushed forward by dilation by `a`. The drift is scaled and
translated, with an integral correction for the change in the centering
cutoff.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 16.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory

noncomputable section

namespace MeasureTheory.ProbabilityMeasure

/-- Scaling every component of a Lévy--Khinchin triple by `n` multiplies
the exponent by `(n : ℂ)`. -/
lemma levyKhinchinExponent_nsmul (τ : LevyKhinchinTriple) (n : ℕ) (t : ℝ) :
    levyKhinchinExponent
        { sigma2 := (n : ℝ) * τ.sigma2
          b := (n : ℝ) * τ.b
          ν := (n : ℕ) • τ.ν } t =
      (n : ℂ) * levyKhinchinExponent τ t := by
  -- Proof comment: every term in the exponent scales linearly with the Gaussian coefficient,
  -- the drift, and the jump measure.
  have hmeasure : (n : ℕ) • τ.ν = (n : ENNReal) • τ.ν :=
    (Nat.cast_smul_eq_nsmul ENNReal n τ.ν).symm
  rw [levyKhinchinExponent, levyKhinchinExponentWithCentering, levyKhinchinExponent,
    levyKhinchinExponentWithCentering, hmeasure, MeasureTheory.integral_smul_measure]
  let J : ℂ :=
    ∫ x : ℝ,
      (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - 1 -
        (((t * levyKhinchinCanonicalCentering x : ℝ) : ℂ) * Complex.I)) ∂τ.ν
  change
      (((-(((n : ℝ) * τ.sigma2) / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
          ((((n : ℝ) * τ.b * t : ℝ) : ℂ) * Complex.I) +
          ((n : ENNReal).toReal : ℝ) • J
        =
      (n : ℂ) *
        (((( -(τ.sigma2 / 2) * t ^ (2 : ℕ) : ℝ) : ℂ)) +
          (((τ.b * t : ℝ) : ℂ) * Complex.I) +
          J)
  have hsmul :
      ((n : ENNReal).toReal : ℝ) • J = (n : ℂ) * J := by
    simp [J, Algebra.smul_def]
  rw [hsmul]
  simp [mul_add, mul_assoc, mul_comm]
  ring

-- Proof sketch: the log-characteristic function of the `n`-fold convolution power is `n` times
-- the original exponent, so the Gaussian coefficient, the drift coefficient, and the Lévy
-- measure all scale by `n`.
/-- If a probability law on `ℝ` has Lévy--Khinchin triple `(σ², b, ν)`,
then the law of the sum of `n` i.i.d. copies has Lévy--Khinchin triple
`((n : ℝ) σ², (n : ℝ) b, n ν)`, realized in Lean as the `n`th convolution power. -/
theorem pow_hasLevyKhinchinRepresentation
    (μ : ProbabilityMeasure ℝ) (τ : LevyKhinchinTriple) (n : ℕ+)
    (hτ : HasLevyKhinchinRepresentation μ τ) :
    HasLevyKhinchinRepresentation (μ ^ (n : ℕ))
      { sigma2 := (n : ℝ) * τ.sigma2
        b := (n : ℝ) * τ.b
        ν := (n : ℕ) • τ.ν } := by
  constructor
  · -- Proof comment: canonicality survives because both the Gaussian coefficient and the Lévy
    -- measure are scaled by a nonnegative factor.
    refine ⟨?_, isCanonicalMeasure_nsmul (n : ℕ) hτ.isCanonicalTriple.isCanonicalMeasure⟩
    exact mul_nonneg (by positivity) hτ.isCanonicalTriple.sigma2_nonneg
  · intro t
    -- Proof comment: the characteristic function of the convolution power is the pointwise
    -- `n`th power, and exponentials turn multiplication of exponents into powers.
    calc
      charFun (μ ^ (n : ℕ)) t = charFun μ t ^ (n : ℕ) := by
        simpa using
          congrArg (fun f : ℝ → ℂ ↦ f t) (ProbabilityMeasure.charFun_pow μ (n : ℕ))
      _ = Complex.exp (levyKhinchinExponent τ t) ^ (n : ℕ) := by
        rw [hτ.charFun_eq_exp]
      _ = Complex.exp (((n : ℕ) : ℂ) * levyKhinchinExponent τ t) := by
        rw [← Complex.exp_nat_mul]
      _ = Complex.exp
            (levyKhinchinExponent
              { sigma2 := (n : ℝ) * τ.sigma2
                b := (n : ℝ) * τ.b
                ν := (n : ℕ) • τ.ν } t) := by
        rw [levyKhinchinExponent_nsmul]

/-- Positive scaling rewrites the cutoff `|a * x| < 1` as
`|x| < 1 / a`. -/
private lemma abs_mul_lt_one_iff {a x : ℝ} (ha : 0 < a) :
    |a * x| < 1 ↔ |x| < 1 / a := by
  rw [abs_mul, abs_of_pos ha, mul_comm, lt_div_iff₀ ha]

/-- Under positive dilation by `a`, the exponent at frequency `t` for the scaled coefficients
and pushed-forward measure equals the original exponent at frequency `a * t` with the
cutoff `x ↦ x 𝟙_{|x| < 1 / a}`. -/
lemma levyKhinchinExponent_map_mul_eq_withScaledCutoff
    (σ2 b : ℝ) (ν : Measure ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    levyKhinchinExponent
        { sigma2 := a ^ (2 : ℕ) * σ2
          b := a * b
          ν := Measure.map (fun x : ℝ ↦ a * x) ν } t =
      levyKhinchinExponentWithCentering σ2 b ν
        (fun x : ℝ ↦ if |x| < 1 / a then x else 0) (a * t) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a (ne_of_gt ha)).toMeasurableEquiv
  -- Proof comment: transport the pushforward integral through the measurable equivalence
  -- `x ↦ a * x`, then rewrite the cutoff as `|x| < 1 / a`.
  have hcutoff :
      ∀ x : ℝ,
        levyKhinchinCanonicalCentering (a * x) = if |x| < 1 / a then a * x else 0 := by
    intro x
    simp only [levyKhinchinCanonicalCentering, abs_mul_lt_one_iff ha]
  have hIntegral :
      ∫ y : ℝ,
          (Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) - 1 -
            (((t * levyKhinchinCanonicalCentering y : ℝ) : ℂ) * Complex.I)) ∂
              Measure.map (fun x : ℝ ↦ a * x) ν
        =
      ∫ x : ℝ,
          (Complex.exp (((t * (a * x) : ℝ) : ℂ) * Complex.I) - 1 -
            (((t * levyKhinchinCanonicalCentering (a * x) : ℝ) : ℂ) * Complex.I)) ∂ν := by
    simpa [e, Function.comp_def] using
      (integral_map_equiv
        (μ := ν)
        e
        (fun y : ℝ ↦
          Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) - 1 -
            (((t * levyKhinchinCanonicalCentering y : ℝ) : ℂ) * Complex.I)))
  rw [levyKhinchinExponent, levyKhinchinExponentWithCentering, levyKhinchinExponentWithCentering,
    hIntegral]
  simp_rw [hcutoff]
  simp [mul_left_comm, mul_comm]
  ring

/-- Positive scaling preserves the Lévy--Khinchin exponent after the
canonical drift correction is added. -/
lemma levyKhinchinExponent_map_mul
    (τ : LevyKhinchinTriple) {a : ℝ} (ha : 0 < a) (hν : IsCanonicalMeasure τ.ν) (t : ℝ) :
    levyKhinchinExponent
        { sigma2 := a ^ (2 : ℕ) * τ.sigma2
          b := a * τ.b +
            a * ∫ x : ℝ,
              ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
          ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } t =
      levyKhinchinExponent τ (a * t) := by
  let g : ℝ → ℝ := fun x : ℝ ↦ if |x| < 1 / a then x else 0
  let driftCorrection : ℝ := ∫ x : ℝ, (g x - (if |x| < 1 then x else 0)) ∂τ.ν
  have hg : Integrable (fun x : ℝ ↦ g x - levyKhinchinCanonicalCentering x) τ.ν := by
    -- Proof comment: this is exactly the affine-centering integrability statement already proved.
    simpa [g, levyKhinchinCanonicalCentering] using integrable_affineCenteringDifference ha hν
  calc
    levyKhinchinExponent
        { sigma2 := a ^ (2 : ℕ) * τ.sigma2
          b := a * τ.b +
            a * ∫ x : ℝ,
              ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
          ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } t
        =
          levyKhinchinExponentWithCentering
            τ.sigma2
            (τ.b + driftCorrection)
            τ.ν g (a * t) := by
              -- Proof comment: reuse the scaled-cutoff normalization with the drift-corrected
              -- coefficient bundled into the `b` parameter.
              simpa [g, driftCorrection, levyKhinchinCanonicalCentering, add_mul, mul_add,
                add_assoc, add_left_comm, add_comm]
                using
                  levyKhinchinExponent_map_mul_eq_withScaledCutoff
                    τ.sigma2 (τ.b + driftCorrection) τ.ν ha t
    _ = levyKhinchinExponentWithCentering τ.sigma2 τ.b τ.ν levyKhinchinCanonicalCentering
          (a * t) := by
            simpa [g, driftCorrection, levyKhinchinCanonicalCentering] using
              congrArg (fun f : ℝ → ℂ ↦ f (a * t))
                (levyKhinchinExponentWithCentering_changeCentering
                  τ.sigma2 τ.b τ.ν hν g hg)
    _ = levyKhinchinExponent τ (a * t) := by
          rfl

/-- Increasing the drift parameter in
`levyKhinchinExponentWithCentering` by `d` adds the linear term `i d t`. -/
private lemma levyKhinchinExponentWithCentering_addDrift
    (σ2 b d : ℝ) (ν : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    levyKhinchinExponentWithCentering σ2 (b + d) ν f t =
      levyKhinchinExponentWithCentering σ2 b ν f t + (((d * t : ℝ) : ℂ) * Complex.I) := by
  simp [levyKhinchinExponentWithCentering, mul_add, add_assoc, add_left_comm, add_comm, mul_comm]

/-- Changing only the drift coefficient adds the linear term `i d t`
to the Lévy--Khinchin exponent. -/
lemma levyKhinchinExponent_addDrift
    (τ : LevyKhinchinTriple) (d t : ℝ) :
    levyKhinchinExponent { sigma2 := τ.sigma2, b := τ.b + d, ν := τ.ν } t =
      levyKhinchinExponent τ t + (((d * t : ℝ) : ℂ) * Complex.I) := by
  -- Proof comment: specialize the centering-level drift rewrite to the canonical centering
  -- function used by `levyKhinchinExponent`.
  simpa [levyKhinchinExponent] using
    levyKhinchinExponentWithCentering_addDrift
      τ.sigma2 τ.b d τ.ν levyKhinchinCanonicalCentering t

/-- Translating the law by `d` only changes the drift coefficient in the
Lévy--Khinchin triple. -/
lemma map_add_const_hasLevyKhinchinRepresentation
    (μ : ProbabilityMeasure ℝ) (τ : LevyKhinchinTriple)
    (hτ : HasLevyKhinchinRepresentation μ τ) (d : ℝ) :
    HasLevyKhinchinRepresentation
      (μ.map (measurable_affineMap 1 d).aemeasurable)
      { sigma2 := τ.sigma2, b := τ.b + d, ν := τ.ν } := by
  constructor
  · -- Proof comment: translation leaves the Gaussian coefficient and Lévy measure unchanged.
    refine ⟨hτ.isCanonicalTriple.sigma2_nonneg, ?_⟩
    simpa using hτ.isCanonicalTriple.isCanonicalMeasure
  · intro t
    -- Proof comment: rewrite the characteristic function of the translated law, then absorb the
    -- translation phase into the drift term of the exponent.
    calc
      charFun (μ.map (measurable_affineMap 1 d).aemeasurable) t
          = charFun (μ : Measure ℝ) t * Complex.exp (((inner ℝ d t : ℝ) : ℂ) * Complex.I) := by
              rw [ProbabilityMeasure.toMeasure_map]
              simpa [measurable_affineMap] using
                (MeasureTheory.charFun_map_add_const (μ := (μ : Measure ℝ)) d t)
      _ = charFun (μ : Measure ℝ) t * Complex.exp (((d * t : ℝ) : ℂ) * Complex.I) := by
            have hinner : inner ℝ d t = d * t := by
              change t * d = d * t
              ring
            rw [hinner]
      _ = Complex.exp (levyKhinchinExponent τ t) *
            Complex.exp (((d * t : ℝ) : ℂ) * Complex.I) := by
              rw [hτ.charFun_eq_exp]
      _ = Complex.exp (levyKhinchinExponent τ t + (((d * t : ℝ) : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add]
      _ = Complex.exp
            (levyKhinchinExponent { sigma2 := τ.sigma2, b := τ.b + d, ν := τ.ν } t) := by
            rw [levyKhinchinExponent_addDrift]

/-- Positive scaling transports a Lévy--Khinchin representation to the
scaled law with the canonical drift correction. -/
lemma map_mul_hasLevyKhinchinRepresentation
    (μ : ProbabilityMeasure ℝ) (τ : LevyKhinchinTriple)
    (hτ : HasLevyKhinchinRepresentation μ τ) {a : ℝ} (ha : 0 < a) :
    HasLevyKhinchinRepresentation
      (μ.map (measurable_affineMap a 0).aemeasurable)
      { sigma2 := a ^ (2 : ℕ) * τ.sigma2
        b := a * τ.b +
          a * ∫ x : ℝ, ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
        ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } := by
  constructor
  · -- Proof comment: the Gaussian coefficient stays nonnegative and the pushed-forward Lévy
    -- measure remains canonical under positive scaling.
    refine ⟨?_, isCanonicalMeasure_map_mul ha hτ.isCanonicalTriple.isCanonicalMeasure⟩
    exact mul_nonneg (by positivity) hτ.isCanonicalTriple.sigma2_nonneg
  · intro t
    -- Proof comment: rewrite the scaled characteristic function and then use the exponent
    -- normalization already proved for positive scaling.
    calc
      charFun (μ.map (measurable_affineMap a 0).aemeasurable) t
          = charFun (μ : Measure ℝ) (a * t) := by
              rw [ProbabilityMeasure.toMeasure_map]
              simpa [measurable_affineMap, zero_add] using
                (MeasureTheory.charFun_map_mul (μ := (μ : Measure ℝ)) a t)
      _ = Complex.exp (levyKhinchinExponent τ (a * t)) := by
            rw [hτ.charFun_eq_exp]
      _ = Complex.exp
            (levyKhinchinExponent
              { sigma2 := a ^ (2 : ℕ) * τ.sigma2
                b := a * τ.b +
                  a * ∫ x : ℝ,
                    ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
                ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } t) := by
            rw [levyKhinchinExponent_map_mul τ ha hτ.isCanonicalTriple.isCanonicalMeasure]

/-- The affine pushforward is the composition of scaling by `a` and then
translating by `d`. -/
private lemma map_affine_measure_eq_map_map (μ : Measure ℝ) {a d : ℝ} :
    ((μ.map (fun x : ℝ ↦ a * x)).map (fun x : ℝ ↦ x + d)) =
      μ.map (fun x : ℝ ↦ a * x + d) := by
  -- Proof comment: `x ↦ a * x + d` is literally the composition of `x ↦ a * x` with the
  -- translation `x ↦ x + d`.
  simpa [Function.comp_def] using
    (Measure.map_map
      (μ := μ)
      (g := fun x : ℝ ↦ x + d)
      (f := fun x : ℝ ↦ a * x)
      (by fun_prop)
      (by fun_prop))

-- Proof sketch: first prove the scale-only representation, then translate it, and finally
-- rewrite the composed pushforward to the single affine map.
/-- If a probability law on `ℝ` has Lévy--Khinchin triple `(σ², b, ν)`, then the
affine image law of `a X + d` for `a > 0` has Lévy--Khinchin triple
`(a² σ², a b + d + a ∫ ((1_{|x| < 1 / a} - 1_{|x| < 1}) x) dν, ν ∘ m_a⁻¹)`. -/
theorem map_affine_hasLevyKhinchinRepresentation
    (μ : ProbabilityMeasure ℝ) (τ : LevyKhinchinTriple)
    (hτ : HasLevyKhinchinRepresentation μ τ) {a d : ℝ} (ha : 0 < a) :
    HasLevyKhinchinRepresentation
      (μ.map (measurable_affineMap a d).aemeasurable)
      { sigma2 := a ^ (2 : ℕ) * τ.sigma2
        b := a * τ.b + d +
          a * ∫ x : ℝ, ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
        ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } := by
  -- Apply dilation and translation in sequence, then identify the affine pushforward.
  have hscale :
      HasLevyKhinchinRepresentation
        (μ.map (measurable_affineMap a 0).aemeasurable)
        { sigma2 := a ^ (2 : ℕ) * τ.sigma2
          b := a * τ.b +
            a * ∫ x : ℝ, ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
          ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } :=
    map_mul_hasLevyKhinchinRepresentation μ τ hτ ha
  have htranslate :
      HasLevyKhinchinRepresentation
        ((μ.map (measurable_affineMap a 0).aemeasurable).map
          (measurable_affineMap 1 d).aemeasurable)
        { sigma2 := a ^ (2 : ℕ) * τ.sigma2
          b := (a * τ.b +
              a * ∫ x : ℝ, ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν) + d
          ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν } :=
    map_add_const_hasLevyKhinchinRepresentation
      (μ := μ.map (measurable_affineMap a 0).aemeasurable)
      (τ := { sigma2 := a ^ (2 : ℕ) * τ.sigma2
              b := a * τ.b +
                a * ∫ x : ℝ,
                  ((if |x| < 1 / a then x else 0) - (if |x| < 1 then x else 0)) ∂τ.ν
              ν := Measure.map (fun x : ℝ ↦ a * x) τ.ν })
      hscale
      d
  have hmap :
      ((μ.map (measurable_affineMap a 0).aemeasurable).map
        (measurable_affineMap 1 d).aemeasurable) =
        μ.map (measurable_affineMap a d).aemeasurable := by
    -- Proof comment: identify the composed probability-measure pushforward with the single
    -- affine pushforward by comparing the underlying measures.
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    simp [map_affine_measure_eq_map_map]
  -- Proof comment: after rewriting the pushforward, only a harmless reordering of the drift term
  -- remains.
  rw [hmap] at htranslate
  simpa [add_assoc, add_left_comm, add_comm] using htranslate

end MeasureTheory.ProbabilityMeasure
