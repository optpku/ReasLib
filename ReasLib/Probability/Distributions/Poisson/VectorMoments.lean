/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Poisson.Moments
public import ReasLib.Probability.Moments.CovarianceMatrix

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Moments of Poisson vectors

A random vector with Poisson coordinate laws has mean equal to its vector of
rates. If the coordinates are independent, the covariance matrix is diagonal
with those same rates on the diagonal. The statements use the real-valued
coordinates obtained by casting the counts.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

open scoped ProbabilityTheory NNReal

namespace ProbabilityTheory

universe u v

/-- If each coordinate of a finite real random vector has Poisson law with its own rate,
the mean vector consists of those rates. -/
theorem integral_eq_rate_of_poisson_coordinates
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} {rate : ι → ℝ≥0}
    (h_poisson : ∀ i, HasLaw (fun ω ↦ X ω i) Po(ℝ, rate i) μ) :
    μ[X] = WithLp.toLp 2 (fun i ↦ (rate i : ℝ)) := by
  have h_coord_int (i : ι) : MeasureTheory.Integrable (fun ω ↦ X ω i) μ := by
    have hid := integrable_id_map_cast_poissonMeasure (rate i)
    rw [← (h_poisson i).map_eq] at hid
    exact hid.comp_aemeasurable (h_poisson i).aemeasurable
  apply PiLp.ext
  intro i
  rw [MeasureTheory.eval_integral_piLp h_coord_int i, PiLp.toLp_apply,
    (h_poisson i).integral_eq, integral_id_map_cast_poissonMeasure]

/-- The centered covariance matrix of a real random vector with mutually independent Poisson
coordinates is diagonal, with the coordinate rates on its diagonal. -/
theorem covarianceMatrix_eq_diagonal_of_poisson_coordinates
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} {rate : ι → ℝ≥0}
    (h_indep : iIndepFun (fun i ω ↦ X ω i) μ)
    (h_poisson : ∀ i, HasLaw (fun ω ↦ X ω i) Po(ℝ, rate i) μ) :
    covarianceMatrix μ X = Matrix.diagonal (fun i ↦ (rate i : ℝ)) := by
  ext i j
  rw [covarianceMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (h_poisson i).covariance_self_eq_poisson_rate
  · rw [ite_eq_right hij]
    exact h_indep.covariance_eq_zero (fun k ↦ (h_poisson k).memLp_two_of_poisson) hij

end ProbabilityTheory
