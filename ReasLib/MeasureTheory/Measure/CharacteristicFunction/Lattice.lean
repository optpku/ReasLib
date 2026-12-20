/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Lattice
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier inversion for lattice measures

For a finite measure on `ℤ^d`, push the measure forward to Euclidean space
and integrate its characteristic function against the conjugate lattice
character at a point. Orthogonality of the characters on `[-π, π)^d`
recovers the singleton mass after normalization by `(2π)^d`.

Consequently, agreement of the characteristic functions on this single
frequency cube determines the lattice measures.
-/

public section

open MeasureTheory
open scoped BigOperators
open scoped RealInnerProductSpace

noncomputable section

/-- After expanding the characteristic function and swapping the order of
integration, the cube integral becomes a `μ`-integral of lattice characters. -/
lemma MeasureTheory.integral_latticeCube_mul_charFun {d : ℕ}
    {μ : Measure (Fin d → ℤ)} [IsFiniteMeasure μ] (x : Fin d → ℤ) :
    ∫ t in latticeFrequencyCube d,
      Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
        charFun (μ.map latticeEmbedding) t ∂volume
      =
        ∫ y,
          ∫ t in latticeFrequencyCube d,
            Complex.exp (((⟪t, latticeEmbedding (y - x)⟫ : ℝ) * Complex.I)) ∂volume ∂μ := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (latticeFrequencyCube d)
  let kernel : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) → ℂ :=
    fun t y ↦
      Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
        Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I))
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν Set.univ = volume (latticeFrequencyCube d) by
      simp [ν]]
    rw [volume_latticeFrequencyCube]
    simp
  have hchar (t : EuclideanSpace ℝ (Fin d)) :
      charFun (μ.map latticeEmbedding) t =
        ∫ y, Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I)) ∂μ := by
    rw [MeasureTheory.charFun_apply]
    simpa using
      (MeasureTheory.integral_map
        (μ := μ) (φ := latticeEmbedding)
        (f := fun y : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (((⟪y, t⟫ : ℝ) * Complex.I)))
        (measurable_of_countable latticeEmbedding).aemeasurable
        ((show Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (((⟪y, t⟫ : ℝ) * Complex.I)) by
          fun_prop).aestronglyMeasurable))
  have hmeasKernel : Measurable (Function.uncurry kernel) := by
    have hmeasEmbedding :
        Measurable (latticeEmbedding : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :=
      measurable_of_countable latticeEmbedding
    dsimp [Function.uncurry, kernel]
    fun_prop
  have hkernel :
      Integrable (Function.uncurry kernel) (ν.prod μ) := by
    have hbound : Integrable (fun _ ↦ (1 : ℝ)) (ν.prod μ) :=
      integrable_const_iff.mpr (.inr (@Measure.prod.instIsFiniteMeasure _ _ _ _ ν μ hν inferInstance))
    refine hbound.mono' hmeasKernel.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      rcases p with ⟨t, y⟩
      have hnormLeft :
          ‖Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I))‖ = 1 := by
        simpa [neg_mul] using Complex.norm_exp_ofReal_mul_I (-((⟪t, latticeEmbedding x⟫ : ℝ)))
      have hnormRight :
          ‖Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I))‖ = 1 := by
        exact Complex.norm_exp_ofReal_mul_I ((⟪latticeEmbedding y, t⟫ : ℝ))
      change
        ‖Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
            Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I))‖ ≤ 1
      rw [norm_mul, hnormLeft, hnormRight]
      norm_num
  -- Proof comment: first expand the characteristic function into a `μ`-integral of phases.
  change
    ∫ t,
      Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
        charFun (μ.map latticeEmbedding) t ∂ν
      =
        ∫ y,
          ∫ t, Complex.exp (((⟪t, latticeEmbedding (y - x)⟫ : ℝ) * Complex.I)) ∂ν ∂μ
  have hlhs :
      ∫ t,
        Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
          charFun (μ.map latticeEmbedding) t ∂ν
        =
          ∫ t, ∫ y, kernel t y ∂μ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [] with t
    calc
      Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
          charFun (μ.map latticeEmbedding) t
          =
            Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
              ∫ y, Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I)) ∂μ := by
                rw [hchar t]
      _ = ∫ y, kernel t y ∂μ := by
            simpa [kernel] using
              (MeasureTheory.integral_const_mul
                (μ := μ)
                (r := Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)))
                (f := fun y : Fin d → ℤ ↦
                  Complex.exp (((⟪latticeEmbedding y, t⟫ : ℝ) * Complex.I)))).symm
  have hrhs :
      ∫ y, ∫ t, kernel t y ∂ν ∂μ
        =
          ∫ y,
            ∫ t, Complex.exp (((⟪t, latticeEmbedding (y - x)⟫ : ℝ) * Complex.I)) ∂ν ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [] with y
    refine integral_congr_ae ?_
    filter_upwards [] with t
    simpa [kernel] using LatticeFourier.invPhase_mul_phase t x y
  exact hlhs.trans <| (MeasureTheory.integral_integral_swap (μ := ν) (ν := μ) hkernel).trans hrhs

-- Proof sketch: view `μ` as a finite measure on `EuclideanSpace ℝ (Fin d)` via
-- `latticeEmbedding`, expand the characteristic function there, and integrate the exponential
-- kernel over the half-open fundamental domain `[-π, π)^d`; the orthogonality of the exponentials
-- kills every lattice point except `x`.
/-- The point mass of a finite measure on `ℤ^d` at `x` is recovered from its
characteristic function by integrating `exp (-i⟪t, x⟫) φ_μ(t)` over `[-π, π)^d`. -/
theorem discreteFourierInversionFormula {d : ℕ} {μ : Measure (Fin d → ℤ)} [IsFiniteMeasure μ]
    (x : Fin d → ℤ) :
    (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) =
      (((2 * Real.pi : ℝ) ^ d)⁻¹ : ℂ) *
        ∫ t in latticeFrequencyCube d,
          Complex.exp (-((⟪t, latticeEmbedding x⟫ : ℝ) * Complex.I)) *
            charFun (μ.map latticeEmbedding) t ∂volume := by
  let c : ℂ := (((2 * Real.pi : ℝ) ^ d : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast pow_ne_zero d (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  -- Proof comment: expand the characteristic function integral, collapse the inner cube integral
  -- by orthogonality, and identify the surviving term with the singleton indicator of `{x}`.
  rw [MeasureTheory.integral_latticeCube_mul_charFun]
  simp_rw [LatticeFourier.integral_character]
  have hindicator :
      (fun y : Fin d → ℤ ↦ if y - x = 0 then c else 0) =
        Set.indicator ({x} : Set (Fin d → ℤ)) (fun _ ↦ c) := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy, sub_eq_zero]
  rw [hindicator, MeasureTheory.integral_indicator_const c (measurableSet_singleton x)]
  calc
    (μ.real ({x} : Set (Fin d → ℤ)) : ℂ)
        = (c⁻¹ * c) * (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) := by
            simp [hc]
    _ = c⁻¹ * ((μ.real ({x} : Set (Fin d → ℤ)) : ℂ) * c) := by
          ring
    _ = (((2 * Real.pi : ℝ) ^ d)⁻¹ : ℂ) * (μ.real ({x} : Set (Fin d → ℤ))) • c := by
          simp [c, Algebra.smul_def, mul_comm]

/-- Finite measures on `ℤ^d` are equal if the characteristic functions of their lattice
pushforwards agree on the half-open fundamental domain `[-π, π)^d`. -/
theorem MeasureTheory.Measure.ext_of_latticeCharFun_eqOn
    {d : ℕ} {μ ν : Measure (Fin d → ℤ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hφ :
      Set.EqOn (charFun (μ.map latticeEmbedding)) (charFun (ν.map latticeEmbedding))
        (latticeFrequencyCube d)) :
    μ = ν := by
  -- Fourier inversion reduces agreement of singleton masses to agreement of the cube integrals.
  rw [MeasureTheory.ext_iff_measureReal_singleton]
  intro x
  apply Complex.ofReal_injective
  rw [discreteFourierInversionFormula (μ := μ) x, discreteFourierInversionFormula (μ := ν) x]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_latticeFrequencyCube d)] with t ht
  rw [hφ ht]
