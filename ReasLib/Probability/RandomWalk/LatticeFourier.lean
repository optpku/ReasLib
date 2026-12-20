/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Lattice
public import ReasLib.Probability.Kernel.MeasureComp
public import ReasLib.Probability.RandomWalk.Lattice
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier formulas for lattice random walks

The characteristic function of the `n`-step law from the origin is the
`n`th power of the one-step characteristic function. For simple symmetric
walk the latter is the average of the coordinate cosines. Even return
probabilities are normalized integrals of even powers of this symbol over
the frequency cube. Shifting every coordinate by π negates the symbol and
preserves its even powers.

For the difference of two independent steps with the same law, the
characteristic function is the original function times its complex conjugate.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate BigOperators ProbabilityTheory Pointwise RealInnerProductSpace

noncomputable section

namespace ProbabilityTheory

/-- The coordinatewise lattice embedding sends the additive origin to
the Euclidean origin. -/
private lemma latticeEmbedding_zero (d : ℕ) :
    latticeEmbedding (0 : LatticePoint d) = (0 : EuclideanSpace ℝ (Fin d)) := by
  -- Proof comment: every coordinate of the embedded origin is zero.
  ext i
  simp

/-- The coordinatewise embedding of the integer lattice into Euclidean space
is an additive homomorphism. -/
@[expose] def latticeEmbeddingAddMonoidHom (d : ℕ) :
    LatticePoint d →+ EuclideanSpace ℝ (Fin d) :=
  { toFun := latticeEmbedding
    map_zero' := by
      ext i
      simp
    map_add' := by
      intro x y
      ext i
      simp }

/-- The characteristic function of the `n`-step origin law is the
`n`th power of the one-step characteristic function. -/
lemma latticeOriginLaw_charFunPow
    {d n : ℕ} (ν : PMF (LatticePoint d)) (t : EuclideanSpace ℝ (Fin d)) :
    charFun ((((Kernel.translate ν.toMeasure ^ n) (0 : LatticePoint d)).map
      latticeEmbedding)) t =
      charFun (ν.toMeasure.map latticeEmbedding) t ^ n := by
  induction n with
  | zero =>
      -- Proof comment: the zero-step origin law is the Dirac mass at `0`, so its characteristic
      -- function is constantly `1`.
      change charFun (Measure.map latticeEmbedding
        (((Kernel.id : Kernel (LatticePoint d) (LatticePoint d))) (0 : LatticePoint d))) t = 1
      rw [Kernel.id_apply, Measure.map_dirac]
      simp [MeasureTheory.charFun_dirac, latticeEmbedding_zero]
  | succ n hn =>
      have hpow : Kernel.translate ν.toMeasure ^ (n + 1) =
          Kernel.translate ν.toMeasure ∘ₖ (Kernel.translate ν.toMeasure ^ n) := by
        simpa [pow_one, Nat.one_add] using Kernel.pow_add (Kernel.translate ν.toMeasure) 1 n
      -- The successor law is one more convolution by `ν`. Transport it through the
      -- additive embedding and use multiplicativity of the characteristic function.
      rw [hpow, Kernel.comp_apply, Kernel.translate_comp_measure]
      rw [show
        Measure.map latticeEmbedding
            (((Kernel.translate ν.toMeasure ^ n) (0 : LatticePoint d)) ∗ ν.toMeasure) =
          (((Kernel.translate ν.toMeasure ^ n) (0 : LatticePoint d)).map latticeEmbedding) ∗
            ν.toMeasure.map latticeEmbedding from
        Measure.map_conv_addMonoidHom (latticeEmbeddingAddMonoidHom d) (by fun_prop)]
      rw [MeasureTheory.charFun_conv, hn, pow_succ]

/-- The even return probability at the origin is the normalized
Fourier-cube integral of the `2n`th power of the one-step characteristic function. -/
lemma symmetricSimpleRandomWalkOriginMass_eq_fourierIntegral
    {D n : ℕ} [NeZero D] :
    ((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^ (2 * n))
        (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)) : ℂ)) =
      (((2 * Real.pi : ℝ) ^ D)⁻¹ : ℂ) *
        ∫ t in latticeFrequencyCube D,
          charFun (((symmetricSimpleRandomWalkStepPMF D).toMeasure).map latticeEmbedding) t ^
            (2 * n) ∂volume := by
  have hFourier :=
    _root_.discreteFourierInversionFormula
      (d := D)
      (μ := ((Kernel.translate (symmetricSimpleRandomWalkStepPMF D).toMeasure ^ (2 * n)) (0 : LatticePoint D)))
      (x := (0 : LatticePoint D))
  -- Proof comment: at the origin the oscillatory Fourier phase is trivial, so the inversion
  -- formula collapses directly to the integral of the `2n`-step symbol.
  simpa
    [latticeEmbedding_zero,
      latticeOriginLaw_charFunPow (ν := symmetricSimpleRandomWalkStepPMF D) (n := 2 * n)]
    using hFourier

/-- The Fourier phase of a signed coordinate step is the
corresponding signed coordinate of `t`. -/
private lemma inner_latticeEmbedding_signedUnitStep
    {D : ℕ} (t : EuclideanSpace ℝ (Fin D)) (b : Bool) (i : Fin D) :
    (inner ℝ (latticeEmbedding ((if b then Pi.single i (1 : ℤ) else Pi.single i (-1)) :
      LatticePoint D)) t : ℝ) =
      if b then t i else -t i := by
  -- Proof comment: expand the Euclidean inner product coordinatewise; only the chosen coordinate
  -- contributes, with sign determined by `b`.
  cases b
  · have hsingle :
        (WithLp.toLp 2 fun j : Fin D ↦ if j = i then (-1 : ℝ) else 0) =
          EuclideanSpace.single i (-1 : ℝ) := by
      ext j
      simp [PiLp.single_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show latticeEmbedding ((Pi.single i (-1 : ℤ) : LatticePoint D)) =
        WithLp.toLp 2 (fun j : Fin D ↦ if j = i then (-1 : ℝ) else 0) by
          ext j
          simp [Pi.single_apply]
      , hsingle]
    simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (-1 : ℝ) t)
  · have hsingle :
        (WithLp.toLp 2 fun j : Fin D ↦ if j = i then (1 : ℝ) else 0) =
          EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [PiLp.single_apply]
    simp only [↓reduceIte]
    rw [show latticeEmbedding ((Pi.single i (1 : ℤ) : LatticePoint D)) =
        WithLp.toLp 2 (fun j : Fin D ↦ if j = i then (1 : ℝ) else 0) by
          ext j
          simp [Pi.single_apply]
      , hsingle]
    simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ) t)

/-- Pairing the two Boolean signs at each coordinate collapses the
phase sum to twice the cosine sum. -/
private lemma signedUnitStepPhaseSum_eq_twoCosineSum
    {D : ℕ} (t : EuclideanSpace ℝ (Fin D)) :
    ∑ s : Bool × Fin D,
      Complex.exp (((inner ℝ (latticeEmbedding ((if s.1 then Pi.single s.2 (1 : ℤ) else
        Pi.single s.2 (-1)) : LatticePoint D)) t : ℝ) * Complex.I)) =
      (((2 : ℝ) : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) := by
  -- Proof comment: split the product index into coordinates and the two sign choices, then use
  -- `Complex.two_cos` on each Boolean fiber.
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  calc
    ∑ i : Fin D,
        (Complex.exp
            (((inner ℝ (latticeEmbedding ((Pi.single i (1 : ℤ)) : LatticePoint D)) t : ℝ) *
              Complex.I)) +
          Complex.exp
            (((inner ℝ (latticeEmbedding ((Pi.single i (-1 : ℤ)) : LatticePoint D)) t : ℝ) *
              Complex.I)))
        = ∑ i : Fin D, (Complex.exp ((t i) * Complex.I) + Complex.exp (-(t i) * Complex.I)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [show (inner ℝ (latticeEmbedding ((Pi.single i (1 : ℤ)) : LatticePoint D)) t : ℝ) =
                t i by
                  simpa using (inner_latticeEmbedding_signedUnitStep (D := D) t true i)]
            rw [show (inner ℝ (latticeEmbedding ((Pi.single i (-1 : ℤ)) : LatticePoint D)) t : ℝ) =
                -t i by
                  simpa using (inner_latticeEmbedding_signedUnitStep (D := D) t false i)]
            simp [neg_mul]
    _ = ∑ i : Fin D, (((2 : ℝ) : ℂ) * (Real.cos (t i) : ℂ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simpa [Complex.ofReal_cos, two_mul] using (Complex.two_cos (t i)).symm
    _ = (((2 : ℝ) : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) := by
          rw [Finset.mul_sum]

/-- The real Fourier symbol of the simple symmetric walk on `ℤ^D`. -/
@[expose] def simpleWalkSymbol (D : ℕ) (t : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)

/-- The complex-valued simple-walk symbol is the complexification of
its real cosine-average formula. -/
private lemma simpleWalkSymbolComplex_eq_ofReal
    {D : ℕ} (t : EuclideanSpace ℝ (Fin D)) :
    (((D : ℝ)⁻¹ : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) =
      (simpleWalkSymbol D t : ℂ) := by
  -- Proof comment: every term in the symbol is already real, so the complex formula is just the
  -- `Complex.ofReal` image of the real cosine average.
  simp [simpleWalkSymbol, Complex.ofReal_sum]

/-- The one-step characteristic function of the symmetric simple walk
is the normalized sum of the coordinate cosines. -/
lemma symmetricSimpleRandomWalkStep_charFun_eq_cosineAverage
    {D : ℕ} [NeZero D] (t : EuclideanSpace ℝ (Fin D)) :
    charFun (((symmetricSimpleRandomWalkStepPMF D).toMeasure).map latticeEmbedding) t =
      (simpleWalkSymbol D t : ℂ) := by
  rw [← simpleWalkSymbolComplex_eq_ofReal]
  let step : Bool × Fin D → LatticePoint D :=
    fun s ↦ if s.1 then Pi.single s.2 (1 : ℤ) else Pi.single s.2 (-1)
  have hmap :
      (((symmetricSimpleRandomWalkStepPMF D).toMeasure).map latticeEmbedding) =
        ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure).map
          (fun s ↦ latticeEmbedding (step s)) := by
    change Measure.map latticeEmbedding
        ((PMF.map step (PMF.uniformOnFintype (Bool × Fin D))).toMeasure) =
      ((PMF.uniformOnFintype (Bool × Fin D)).toMeasure).map
        (fun s ↦ latticeEmbedding (step s))
    rw [← PMF.toMeasure_map (p := PMF.uniformOnFintype (Bool × Fin D))
      (f := step) (hf := measurable_of_finite step)]
    rw [Measure.map_map]
    · rfl
    · exact measurable_of_countable latticeEmbedding
    · exact measurable_of_finite step
  rw [MeasureTheory.charFun_apply]
  rw [hmap]
  have hExpMeas :
      Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦
        Complex.exp (((inner ℝ x t : ℝ) * Complex.I))) := by
    fun_prop
  rw [MeasureTheory.integral_map (measurable_of_finite _).aemeasurable
    hExpMeas.stronglyMeasurable.aestronglyMeasurable]
  rw [PMF.integral_eq_sum]
  -- Proof comment: expand the uniform step law on `Bool × Fin D`, collapse the phase sum with
  -- the earlier signed-step lemma, and simplify the uniform weight `1 / (2D)`.
  calc
    ∑ s : Bool × Fin D,
        ((((PMF.uniformOnFintype (Bool × Fin D)) s).toReal : ℂ) *
          Complex.exp (((inner ℝ (latticeEmbedding (step s)) t : ℝ) * Complex.I)))
      = ((((Fintype.card (Bool × Fin D) : ℕ) : ℝ)⁻¹ : ℂ) *
          ∑ s : Bool × Fin D,
            Complex.exp (((inner ℝ (latticeEmbedding (step s)) t : ℝ) * Complex.I))) := by
            simp [PMF.uniformOnFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              ← Finset.mul_sum]
    _ = ((((2 * D : ℕ) : ℝ)⁻¹ : ℂ) *
          (((2 : ℝ) : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ))) := by
            rw [signedUnitStepPhaseSum_eq_twoCosineSum]
            simp [Fintype.card_prod, Fintype.card_bool]
    _ = (((D : ℝ)⁻¹ : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) := by
          have hD0 : (D : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne D)
          have hscalar : (((2 * D : ℕ) : ℝ)⁻¹ * 2 : ℝ) = (D : ℝ)⁻¹ := by
            have htwo : (((2 * D : ℕ) : ℝ)) = 2 * (D : ℝ) := by
              norm_num
            rw [htwo]
            field_simp [hD0]
          let S : ℂ := ∑ i : Fin D, (Real.cos (t i) : ℂ)
          calc
            ((((2 * D : ℕ) : ℝ)⁻¹ : ℂ) * (((2 : ℝ) : ℂ) * S))
              = ((((((2 * D : ℕ) : ℝ)⁻¹) * 2 : ℝ) : ℂ) * S) := by
                  rw [← mul_assoc]
                  simp [Complex.ofReal_mul]
            _ = (((D : ℝ)⁻¹ : ℂ) * S) := by
                  have hscalarC : ((((((2 * D : ℕ) : ℝ)⁻¹) * 2 : ℝ) : ℂ)) = (((D : ℝ)⁻¹ : ℂ)) := by
                    exact_mod_cast hscalar
                  rw [hscalarC]
            _ = (((D : ℝ)⁻¹ : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) := by
                  rfl

/-- The even return probability at the origin is the normalized cube
integral of the simple-walk symbol `D⁻¹ ∑ᵢ cos(tᵢ)` raised to the `2n`th power. -/
lemma symmetricSimpleRandomWalkOriginMass_eq_cubeIntegral
    {D n : ℕ} [NeZero D] :
    ((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^ (2 * n))
        (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)))) =
      ((2 * Real.pi) ^ D)⁻¹ *
        ∫ t in latticeFrequencyCube D,
          (((D : ℝ)⁻¹) * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n) ∂volume := by
  have hFourier :
      (((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^ (2 * n))
          (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)) : ℝ) : ℂ)) =
        (((2 * Real.pi : ℝ) ^ D)⁻¹ : ℂ) *
          ∫ t in latticeFrequencyCube D,
            charFun (((symmetricSimpleRandomWalkStepPMF D).toMeasure).map latticeEmbedding) t ^
              (2 * n) ∂volume := by
    simpa using symmetricSimpleRandomWalkOriginMass_eq_fourierIntegral (D := D) (n := n)
  have hIntegral :
      (∫ t in latticeFrequencyCube D,
          ((((D : ℝ)⁻¹ : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) ^ (2 * n)) ∂volume) =
        ∫ t in latticeFrequencyCube D,
          ((((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n) : ℝ) : ℂ) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [simpleWalkSymbolComplex_eq_ofReal, Complex.ofReal_pow, simpleWalkSymbol]
  have hIntegralReal :
      (∫ t in latticeFrequencyCube D,
          ((((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n) : ℝ) : ℂ) ∂volume) =
        ((∫ t in latticeFrequencyCube D,
            (((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n)) ∂volume : ℝ) : ℂ) := by
    simpa using
      (integral_complex_ofReal
        (μ := volume.restrict (latticeFrequencyCube D))
        (f := fun t : EuclideanSpace ℝ (Fin D) ↦
          (((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n))))
  have hComplex :
      (((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^ (2 * n))
          (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)) : ℝ) : ℂ)) =
        ((((2 * Real.pi) ^ D)⁻¹ *
            ∫ t in latticeFrequencyCube D,
              (((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n)) ∂volume : ℝ) : ℂ) := by
    calc
      (((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^ (2 * n))
          (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)) : ℝ) : ℂ))
        = (((2 * Real.pi : ℝ) ^ D)⁻¹ : ℂ) *
            ∫ t in latticeFrequencyCube D,
              charFun (((symmetricSimpleRandomWalkStepPMF D).toMeasure).map latticeEmbedding) t ^
                (2 * n) ∂volume := hFourier
      _ = (((2 * Real.pi : ℝ) ^ D)⁻¹ : ℂ) *
            ∫ t in latticeFrequencyCube D,
              ((((D : ℝ)⁻¹ : ℂ) * ∑ i : Fin D, (Real.cos (t i) : ℂ)) ^ (2 * n)) ∂volume := by
              congr 1
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [symmetricSimpleRandomWalkStep_charFun_eq_cosineAverage,
                ← simpleWalkSymbolComplex_eq_ofReal]
      _ = ((((2 * Real.pi) ^ D)⁻¹ *
              ∫ t in latticeFrequencyCube D,
                (((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (t i)) ^ (2 * n)) ∂volume : ℝ) : ℂ) := by
              rw [hIntegral, hIntegralReal]
              simp [Complex.ofReal_mul]
  exact Complex.ofReal_injective hComplex

/-- The cosine-average symbol is globally bounded by `1` in absolute
value. -/
lemma simpleWalkSymbol_abs_le_one
    {D : ℕ} [NeZero D] (t : EuclideanSpace ℝ (Fin D)) :
    |simpleWalkSymbol D t| ≤ 1 := by
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  have hDinv_nonneg : 0 ≤ (D : ℝ)⁻¹ := by
    positivity
  -- Proof comment: bound the average by the average of the coordinatewise absolute values, and
  -- then use `|cos| ≤ 1` at each coordinate.
  calc
    |simpleWalkSymbol D t|
      = (D : ℝ)⁻¹ * |∑ i : Fin D, Real.cos (t i)| := by
          rw [simpleWalkSymbol, abs_mul, abs_of_nonneg hDinv_nonneg]
    _ ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, |Real.cos (t i)| := by
          refine mul_le_mul_of_nonneg_left ?_ hDinv_nonneg
          simpa using
            (Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i : Fin D ↦ Real.cos (t i)))
    _ ≤ (D : ℝ)⁻¹ * ∑ _i : Fin D, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hDinv_nonneg
          exact Finset.sum_le_sum fun i _ ↦ Real.abs_cos_le_one (t i)
    _ = 1 := by
          simp [hD0]

/-- The origin is one of the two points where the symbol reaches its
maximal absolute value. -/
lemma simpleWalkSymbol_zero
    {D : ℕ} [NeZero D] :
    simpleWalkSymbol D (0 : EuclideanSpace ℝ (Fin D)) = 1 := by
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  -- Proof comment: every cosine equals `1` at the origin, so the average stays `1`.
  simp [simpleWalkSymbol, hD0]

/-- The translated peak `(-π, …, -π)` is the other extremal point of
the symbol on the frequency cube. -/
lemma simpleWalkSymbol_negPi
    {D : ℕ} [NeZero D] :
    simpleWalkSymbol D (WithLp.toLp 2 (fun _ : Fin D ↦ -Real.pi)) = -1 := by
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  -- Proof comment: every cosine equals `-1` at `-π`, so the average is exactly `-1`.
  simp [simpleWalkSymbol, hD0]

/-- Shifting every coordinate by `π` flips the sign of the simple-walk
symbol. -/
lemma simpleWalkSymbol_sub_pi
    {D : ℕ} [NeZero D] (t : EuclideanSpace ℝ (Fin D)) :
    simpleWalkSymbol D (WithLp.toLp 2 (fun i : Fin D ↦ t i - Real.pi)) = -simpleWalkSymbol D t := by
  -- Proof comment: the identity is coordinatewise `cos (x - π) = - cos x`.
  rw [simpleWalkSymbol, simpleWalkSymbol]
  simp_rw [Real.cos_sub_pi]
  calc
    (D : ℝ)⁻¹ * ∑ x : Fin D, -Real.cos (t x)
      = (D : ℝ)⁻¹ * (-(∑ x : Fin D, Real.cos (t x))) := by simp
    _ = -((D : ℝ)⁻¹ * ∑ x : Fin D, Real.cos (t x)) := by ring

/-- The even powers of the symbol agree on the two peak charts related
by the `π`-translation. -/
private lemma simpleWalkSymbol_sub_pi_evenPow
    {D n : ℕ} [NeZero D] (t : EuclideanSpace ℝ (Fin D)) :
    simpleWalkSymbol D (WithLp.toLp 2 (fun i : Fin D ↦ t i - Real.pi)) ^ (2 * n) =
      simpleWalkSymbol D t ^ (2 * n) := by
  -- Proof comment: the shift only changes the sign, and the exponent `2 * n` is even.
  rw [simpleWalkSymbol_sub_pi]
  simp

/-- The open cube `(-ε, ε)^d` in the Euclidean frequency space
attached to `ℤ^d`. -/
@[expose] def latticeOpenCube (ε : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t | ∀ i, |t i| < ε}

/-- Membership in `latticeOpenCube ε d` is the defining
coordinatewise bound. -/
theorem mem_latticeOpenCube_iff {ε : ℝ} {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ latticeOpenCube ε d ↔ ∀ i, |t i| < ε := by
  -- Proof comment: `latticeOpenCube` was defined by these coordinate inequalities.
  rfl

/-- The characteristic function of the difference step law is
`φ(t) * conj φ(t)` for the base characteristic function `φ`. -/
lemma differenceStepPMF_charFun_eq_mul_conj
    {d : ℕ} (ν : PMF (LatticePoint d))
    (t : EuclideanSpace ℝ (Fin d)) :
    charFun ((differenceStepPMF ν).toMeasure.map latticeEmbedding) t =
      charFun (ν.toMeasure.map latticeEmbedding) t *
        conj (charFun (ν.toMeasure.map latticeEmbedding) t) := by
  have hnegMap :
      ((ν.toMeasure.map (fun x : LatticePoint d ↦ -x)).map latticeEmbedding) =
        ((ν.toMeasure.map latticeEmbedding).map fun x : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • x) := by
    -- Proof comment: negating a lattice point and then embedding is the same as embedding first
    -- and then scaling by `-1` in the Euclidean target.
    have hcomp :
        latticeEmbedding ∘ (fun x : LatticePoint d ↦ -x) =
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • x) ∘ latticeEmbedding := by
      funext x
      ext i
      simp [latticeEmbedding]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [hcomp]
  -- Proof comment: transport the convolution identity through the additive lattice embedding,
  -- then use `charFun_conv` and identify the reflected factor with the complex conjugate.
  rw [differenceStepPMF_toMeasure_eq_conv_map_neg]
  have hmapconv :
      Measure.map latticeEmbedding (ν.toMeasure ∗ Measure.map (fun x : LatticePoint d ↦ -x) ν.toMeasure) =
        (Measure.map latticeEmbedding ν.toMeasure) ∗
          Measure.map latticeEmbedding (Measure.map (fun x : LatticePoint d ↦ -x) ν.toMeasure) := by
    simpa [latticeEmbeddingAddMonoidHom] using
      (Measure.map_conv_addMonoidHom
        (μ := ν.toMeasure)
        (ν := Measure.map (fun x : LatticePoint d ↦ -x) ν.toMeasure)
        (latticeEmbeddingAddMonoidHom d) (by fun_prop))
  rw [hmapconv]
  rw [MeasureTheory.charFun_conv]
  congr 1
  calc
    charFun (((ν.toMeasure.map (fun x : LatticePoint d ↦ -x)).map latticeEmbedding)) t =
        charFun
          (((ν.toMeasure.map latticeEmbedding).map
            fun x : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • x)) t := by
              rw [hnegMap]
    _ = charFun (ν.toMeasure.map latticeEmbedding) ((-1 : ℝ) • t) := by
          simpa using
            (MeasureTheory.charFun_map_smul
              (μ := ν.toMeasure.map latticeEmbedding) (-1) t)
    _ = charFun (ν.toMeasure.map latticeEmbedding) (-t) := by
          simp
    _ = conj (charFun (ν.toMeasure.map latticeEmbedding) t) := by
          exact MeasureTheory.charFun_neg t

end ProbabilityTheory
