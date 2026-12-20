/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Weak convergence on finite discrete spaces

On a finite discrete space, evaluation of a probability measure at a
singleton is continuous for the weak topology. Conversely, convergence of
every singleton mass implies weak convergence, since integration reduces
to a finite sum. Closed sets of probability measures on such a space are
Borel measurable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

universe u

namespace MeasureTheory.ProbabilityMeasure

variable {S : Type u} [MeasurableSpace S]
variable [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

/-- The singleton mass of a probability measure varies continuously in
the weak topology on a finite discrete alphabet. -/
theorem continuous_real_singleton [Fintype S] (a : S) :
    Continuous fun ν : ProbabilityMeasure S ↦ (ν : Measure S).real {a} := by
  classical
  let f : BoundedContinuousFunction S ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun x : S ↦ if x = a then 1 else 0) 1 <| by
        intro x
        by_cases hx : x = a
        · simp [hx]
        · simp [hx]
  have hEq :
      (fun ν : ProbabilityMeasure S ↦ (ν : Measure S).real {a}) =
        fun ν : ProbabilityMeasure S ↦ ∫ x, f x ∂(ν : Measure S) := by
    funext ν
    -- Proof comment: on a finite discrete alphabet, the integral is the finite weighted sum of
    -- point masses, and only the singleton `{a}` contributes.
    rw [MeasureTheory.integral_fintype (μ := (ν : Measure S)) (f := fun x : S ↦ f x)
      (BoundedContinuousFunction.integrable (ν : Measure S) f)]
    simp [f, smul_eq_mul]
  rw [hEq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- Coordinatewise convergence of singleton masses determines weak
convergence of probability measures on a finite discrete alphabet. -/
theorem tendsto_of_forall_real_singleton_tendsto
    [Fintype S] {ι : Type*} {l : Filter ι}
    {νn : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hνn : ∀ a : S,
      Tendsto (fun n ↦ (νn n : Measure S).real {a}) l
        (𝓝 ((ν : Measure S).real {a}))) :
    Tendsto νn l (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hIntegral (ρ : ProbabilityMeasure S) :
      ∫ x, f x ∂(ρ : Measure S) = ∑ a : S, (ρ : Measure S).real {a} * f a := by
    -- Proof comment: on a finite discrete alphabet, the Bochner integral is the finite weighted
    -- sum of the singleton masses.
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_fintype (μ := (ρ : Measure S)) (f := fun x : S ↦ f x)
        (BoundedContinuousFunction.integrable (ρ : Measure S) f))
  rw [show (fun n ↦ ∫ x, f x ∂(νn n : Measure S)) =
      fun n ↦ ∑ a : S, (νn n : Measure S).real {a} * f a by
        funext n
        exact hIntegral (νn n)]
  rw [show ∫ x, f x ∂(ν : Measure S) =
      ∑ a : S, (ν : Measure S).real {a} * f a by
        exact hIntegral ν]
  -- Proof comment: every test integral is a finite sum of convergent singleton-mass coordinates.
  exact tendsto_finsetSum _ fun a _ ↦ by
    simpa [mul_comm] using (hνn a).const_mul (f a)

/-- On a finite discrete alphabet, weakly closed sets of probability measures are measurable
for the inherited Giry sigma-algebra, via the embedding by real singleton masses. -/
theorem measurableSet_of_isClosed_of_finite
    [Fintype S] {s : Set (ProbabilityMeasure S)} (hs : IsClosed s) :
    MeasurableSet s := by
  classical
  let coordinateMass : ProbabilityMeasure S → S → ℝ :=
    fun ν a ↦ (ν : Measure S).real {a}
  have hCoordinateMass_cont : Continuous coordinateMass := by
    -- Proof comment: every coordinate is the continuous singleton-mass map, so the product map
    -- into the finite coordinate space is continuous.
    refine continuous_pi ?_
    intro a
    simpa [coordinateMass] using continuous_real_singleton (S := S) a
  have hCoordinateMass_injective : Function.Injective coordinateMass := by
    intro ν₁ ν₂ hEq
    apply ProbabilityMeasure.toMeasure_injective
    have hPmf :
        ((ν₁ : Measure S).toPMF) = ((ν₂ : Measure S).toPMF) := by
      ext a
      have hSingleton :
          (ν₁ : Measure S) {a} = (ν₂ : Measure S) {a} := by
        -- Proof comment: equality of the coordinate map is exactly equality of all singleton
        -- masses after converting back from `Measure.real`.
        have hReal := congrArg ENNReal.ofReal (congrFun hEq a)
        simpa [coordinateMass, Measure.real] using hReal
      simpa [Measure.toPMF_apply] using hSingleton
    -- Proof comment: on a countable singleton-measurable space, a probability measure is
    -- determined by its `PMF` of singleton masses.
    simpa [Measure.toPMF_toMeasure] using congrArg PMF.toMeasure hPmf
  have hCoordinateMass_closedEmbedding : Topology.IsClosedEmbedding coordinateMass :=
    hCoordinateMass_cont.isClosedEmbedding hCoordinateMass_injective
  have hCoordinateMass_measurable : Measurable coordinateMass := by
    -- Proof comment: the Giry measurable space is generated by coordinate evaluations on
    -- measurable sets, and each singleton is measurable on the discrete alphabet.
    refine Measurable.of_eval ?_
    intro a
    exact
      ((Measure.measurable_coe (measurableSet_singleton a)).ennreal_toReal).comp
        measurable_subtype_coe
  have hImageMeasurable : MeasurableSet (coordinateMass '' s) := by
    -- Proof comment: the closed image sits in the finite-dimensional coordinate simplex, so it is
    -- Borel measurable there.
    exact
      ((hCoordinateMass_closedEmbedding.isClosed_iff_image_isClosed).1 hs).measurableSet
  have hPreimage :
      s = coordinateMass ⁻¹' (coordinateMass '' s) := by
    -- Proof comment: injectivity identifies `s` with the preimage of its coordinate image.
    ext ν
    constructor
    · intro hν
      exact ⟨ν, hν, rfl⟩
    · intro hν
      rcases hν with ⟨ν', hν', hEqν⟩
      simpa [hCoordinateMass_injective hEqν] using hν'
  rw [hPreimage]
  exact hCoordinateMass_measurable hImageMeasurable

end MeasureTheory.ProbabilityMeasure
