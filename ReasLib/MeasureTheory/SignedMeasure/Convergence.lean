/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import ReasLib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
public import ReasLib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak and vague convergence of signed measures

Test integrals are defined by subtracting the integrals against the two
Jordan parts. Bounded continuous tests define the weak topology on signed
measures, and compactly supported continuous tests define vague convergence
for sequences of Radon signed measures. Setwise convergence together with
a uniform bound on total variation implies weak convergence. The file also
computes the Jordan decomposition and test integrals for differences of
Dirac masses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction CompactlySupported Topology

universe u

namespace MeasureTheory.SignedMeasure

section General

variable {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Integration of a bounded continuous real-valued test function against a signed measure, via
its Jordan decomposition. It subtracts the integral against the negative part from the
integral against the positive part. -/
def weakIntegral (f : E →ᵇ ℝ) : SignedMeasure E → ℝ :=
  fun φ ↦
    ∫ x, f x ∂φ.toJordanDecomposition.posPart - ∫ x, f x ∂φ.toJordanDecomposition.negPart

omit [BorelSpace E] in
/-- The weak integral is the positive Jordan part integral minus the negative part integral. -/
@[simp] theorem weakIntegral_apply (f : E →ᵇ ℝ) (φ : SignedMeasure E) :
    weakIntegral f φ =
      ∫ x, f x ∂φ.toJordanDecomposition.posPart -
        ∫ x, f x ∂φ.toJordanDecomposition.negPart :=
  rfl

/-- Integration of a compactly supported continuous real-valued test function against a signed
measure. The test is viewed as a bounded continuous function. -/
def vagueIntegral (f : C_c(E, ℝ)) : SignedMeasure E → ℝ :=
  weakIntegral f.toBoundedContinuousFunction

omit [BorelSpace E] in
/-- The vague integral is the positive Jordan part integral minus the negative part integral. -/
@[simp] theorem vagueIntegral_apply (f : C_c(E, ℝ)) (φ : SignedMeasure E) :
    vagueIntegral f φ =
      ∫ x, f x ∂φ.toJordanDecomposition.posPart -
        ∫ x, f x ∂φ.toJordanDecomposition.negPart :=
  rfl

/-- The zero signed measure has zero weak integral against every bounded continuous real-valued
test function. -/
theorem weakIntegral_zero (f : E →ᵇ ℝ) : weakIntegral f 0 = 0 := by
  -- The zero signed measure has trivial positive and negative parts.
  simp [weakIntegral, SignedMeasure.toJordanDecomposition_zero]

/-- A signed measure is Radon when both parts of its Jordan decomposition are Radon measures. -/
def IsRadon (φ : SignedMeasure E) : Prop :=
  IsRadonMeasure φ.toJordanDecomposition.posPart ∧
    IsRadonMeasure φ.toJordanDecomposition.negPart

/-- The weak topology on signed measures is the coarsest topology making integration against every
bounded continuous real-valued test function continuous. -/
@[reducible] def weakTopology (E : Type u) [MetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    TopologicalSpace (SignedMeasure E) :=
  ⨅ f : E →ᵇ ℝ, TopologicalSpace.induced (weakIntegral f) inferInstance

/-- Signed measures on a metric Borel space carry the weak topology of bounded continuous tests. -/
instance instTopologicalSpaceSignedMeasure :
    TopologicalSpace (SignedMeasure E) :=
  weakTopology E

/-- A sequence of signed measures converges weakly when it converges in the topology
`SignedMeasure.weakTopology`. -/
def weaklyConvergesTo (φs : ℕ → SignedMeasure E) (φ : SignedMeasure E) : Prop :=
  Tendsto φs atTop (𝓝 φ)

/-- A family of signed measures converges in the weak topology along a filter exactly when
every bounded continuous real-valued test integral converges along that filter. -/
theorem tendsto_weak_iff {ι : Type*} {l : Filter ι} {φs : ι → SignedMeasure E}
    {φ : SignedMeasure E} :
    Tendsto φs l (𝓝 φ) ↔
      ∀ f : E →ᵇ ℝ, Tendsto (fun i ↦ weakIntegral f (φs i)) l (𝓝 (weakIntegral f φ)) := by
  change Tendsto φs l (@nhds _ (weakTopology E) φ) ↔ _
  simp [nhds_iInf, nhds_induced, Filter.tendsto_iInf,
    Filter.tendsto_comap_iff, Function.comp_def]

/-- A sequence of signed measures converges weakly exactly when every bounded continuous
real-valued test integral converges. -/
theorem weaklyConvergesTo_iff {φs : ℕ → SignedMeasure E} {φ : SignedMeasure E} :
    weaklyConvergesTo φs φ ↔
      ∀ f : E →ᵇ ℝ,
        Tendsto (fun n ↦ weakIntegral f (φs n)) atTop (𝓝 (weakIntegral f φ)) :=
  tendsto_weak_iff

/-- Weak convergence to the zero signed measure amounts to convergence of every bounded continuous
test integral to `0`. -/
theorem weaklyConvergesTo_zero_iff (φs : ℕ → SignedMeasure E) :
    weaklyConvergesTo φs 0 ↔
      ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ weakIntegral f (φs n)) atTop (𝓝 0) := by
  constructor
  · intro h f
    simpa [weakIntegral, SignedMeasure.toJordanDecomposition_zero] using
      (weaklyConvergesTo_iff.mp h) f
  · intro h
    exact weaklyConvergesTo_iff.mpr fun f ↦ by
      simpa [weakIntegral, SignedMeasure.toJordanDecomposition_zero] using h f

/-- A sequence of signed measures converges vaguely when both the limit and the whole sequence are
Radon signed measures and all compactly supported continuous real-valued test integrals converge. -/
def vaguelyConvergesTo (φs : ℕ → SignedMeasure E) (φ : SignedMeasure E) : Prop :=
  IsRadon φ ∧
    (∀ n, IsRadon (φs n)) ∧
    ∀ f : C_c(E, ℝ), Tendsto (fun n ↦ vagueIntegral f (φs n)) atTop (𝓝 (vagueIntegral f φ))

omit [BorelSpace E] in
/-- Vague convergence of signed measures means exactly convergence of integrals against all
compactly supported continuous real-valued test functions, together with the Radon conditions
on the sequence and its limit. -/
theorem vaguelyConvergesTo_iff (φs : ℕ → SignedMeasure E) (φ : SignedMeasure E) :
    vaguelyConvergesTo φs φ ↔
      IsRadon φ ∧
        (∀ n, IsRadon (φs n)) ∧
        ∀ f : C_c(E, ℝ),
          Tendsto (fun n ↦ vagueIntegral f (φs n)) atTop (𝓝 (vagueIntegral f φ)) :=
  Iff.rfl

/-- Evaluating a signed measure on a measurable set is the difference of
the Jordan positive and negative masses on that set. -/
private theorem apply_eq_jordanDifference
    {E : Type u} [MeasurableSpace E] (ψ : SignedMeasure E) {A : Set E} (hA : MeasurableSet A) :
    ψ A = ψ.toJordanDecomposition.posPart.real A - ψ.toJordanDecomposition.negPart.real A := by
  -- Proof comment: this is the defining relation of the Jordan decomposition, evaluated on `A`.
  simpa [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hA] using
    (congrArg (fun t : SignedMeasure E ↦ t A)
      (SignedMeasure.toSignedMeasure_toJordanDecomposition ψ)).symm

/-- The superlevel-mass function of a bounded-continuous test is
strongly measurable for every signed measure. -/
private theorem aestronglyMeasurable_superlevelApply
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ψ : SignedMeasure E) (g : E →ᵇ ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ ψ {x : E | t ≤ g x})
      (volume.restrict (Set.Ioc 0 ‖g‖)) := by
  have hPosMeas :
      Measurable (fun t : ℝ ↦ ψ.toJordanDecomposition.posPart {x : E | t ≤ g x}) := by
    exact Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦ hst.trans hx
  have hNegMeas :
      Measurable (fun t : ℝ ↦ ψ.toJordanDecomposition.negPart {x : E | t ≤ g x}) := by
    exact Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦ hst.trans hx
  have hEq :
      (fun t : ℝ ↦ ψ {x : E | t ≤ g x}) =
        fun t : ℝ ↦
          ψ.toJordanDecomposition.posPart.real {x : E | t ≤ g x} -
            ψ.toJordanDecomposition.negPart.real {x : E | t ≤ g x} := by
    ext t
    exact apply_eq_jordanDifference ψ (g.continuous.measurable measurableSet_Ici)
  -- Proof comment: rewrite the signed mass through the Jordan decomposition and use measurability
  -- of the two monotone superlevel-mass coordinates.
  rw [hEq]
  exact ((Measurable.ennreal_toReal hPosMeas).aestronglyMeasurable).sub
    ((Measurable.ennreal_toReal hNegMeas).aestronglyMeasurable)

/-- The superlevel real-mass function of a finite measure is strongly
measurable on the bounded layer-cake interval. -/
private theorem aestronglyMeasurable_measureReal_superlevel
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (g : E →ᵇ ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ ν.real {x : E | t ≤ g x})
      (volume.restrict (Set.Ioc 0 ‖g‖)) := by
  have hmeas : Measurable (fun t : ℝ ↦ ν {x : E | t ≤ g x}) := by
    exact Antitone.measurable fun s t hst ↦ measure_mono fun x hx ↦ hst.trans hx
  -- Proof comment: the superlevel masses are monotone in the threshold, hence measurable before
  -- coercing from `ℝ≥0∞` to `ℝ`.
  simpa [measureReal_def] using (Measurable.ennreal_toReal hmeas).aestronglyMeasurable

/-- The real-valued superlevel-mass function of a finite measure is
integrable on the bounded layer-cake interval. -/
private theorem integrable_measureReal_superlevel
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (g : E →ᵇ ℝ) :
    Integrable
      (fun t : ℝ ↦ ν.real {x : E | t ≤ g x})
      (volume.restrict (Set.Ioc 0 ‖g‖)) := by
  -- Proof comment: every superlevel mass is bounded by the total mass `ν.real univ`, so the
  -- finite interval measure makes the outer integral integrable.
  refine Integrable.of_bound (aestronglyMeasurable_measureReal_superlevel ν g)
    (ν.real Set.univ) ?_
  exact Filter.Eventually.of_forall fun t ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      (measureReal_mono (Set.subset_univ {x : E | t ≤ g x}))

/-- The signed superlevel-mass function of a bounded-continuous test is
integrable on the bounded layer-cake interval. -/
private theorem integrable_superlevelApply
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ψ : SignedMeasure E) (g : E →ᵇ ℝ) :
    Integrable
      (fun t : ℝ ↦ ψ {x : E | t ≤ g x})
      (volume.restrict (Set.Ioc 0 ‖g‖)) := by
  -- Proof comment: the total-variation norm controls the signed mass of every superlevel set.
  refine Integrable.of_bound (aestronglyMeasurable_superlevelApply ψ g)
    (SignedMeasure.totalVariationNorm E ψ) ?_
  exact Filter.Eventually.of_forall fun t ↦ by
    have hA : MeasurableSet {x : E | t ≤ g x} := g.continuous.measurable measurableSet_Ici
    simpa [Real.norm_eq_abs] using
      (SignedMeasure.abs_apply_le_totalVariationNorm hA ψ)

/-- For a nonnegative bounded-continuous test, the signed weak integral
is the layer-cake integral of the signed superlevel masses. -/
private theorem weakIntegral_eq_integral_superlevelApply
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ψ : SignedMeasure E) (g : E →ᵇ ℝ) (hg_nonneg : ∀ x, 0 ≤ g x) :
    weakIntegral g ψ =
      ∫ t, ψ {x : E | t ≤ g x} ∂(volume.restrict (Set.Ioc 0 ‖g‖)) := by
  let I : Set ℝ := Set.Ioc 0 ‖g‖
  have hPos :
      ∫ x, g x ∂ψ.toJordanDecomposition.posPart =
        ∫ t, ψ.toJordanDecomposition.posPart.real {x : E | t ≤ g x} ∂(volume.restrict I) := by
    -- Proof comment: apply the nonnegative layer-cake formula to the Jordan positive part.
    simpa [I] using
      (BoundedContinuousFunction.integral_eq_integral_meas_le g
        ψ.toJordanDecomposition.posPart (Eventually.of_forall hg_nonneg))
  have hNeg :
      ∫ x, g x ∂ψ.toJordanDecomposition.negPart =
        ∫ t, ψ.toJordanDecomposition.negPart.real {x : E | t ≤ g x} ∂(volume.restrict I) := by
    -- Proof comment: the same layer-cake rewrite applies to the Jordan negative part.
    simpa [I] using
      (BoundedContinuousFunction.integral_eq_integral_meas_le g
        ψ.toJordanDecomposition.negPart (Eventually.of_forall hg_nonneg))
  have hPosInt :
      Integrable
        (fun t : ℝ ↦ ψ.toJordanDecomposition.posPart.real {x : E | t ≤ g x})
        (volume.restrict I) := by
    exact integrable_measureReal_superlevel ψ.toJordanDecomposition.posPart g
  have hNegInt :
      Integrable
        (fun t : ℝ ↦ ψ.toJordanDecomposition.negPart.real {x : E | t ≤ g x})
        (volume.restrict I) := by
    exact integrable_measureReal_superlevel ψ.toJordanDecomposition.negPart g
  -- Proof comment: after rewriting both Jordan integrals by layer-cake, combine them into one
  -- signed outer integral and collapse the integrand back to `ψ`.
  rw [weakIntegral, hPos, hNeg]
  change
    ∫ t, ψ.toJordanDecomposition.posPart.real {x : E | t ≤ g x} ∂(volume.restrict I) -
      ∫ t, ψ.toJordanDecomposition.negPart.real {x : E | t ≤ g x} ∂(volume.restrict I) =
        ∫ t, ψ {x : E | t ≤ g x} ∂(volume.restrict I)
  rw [← integral_sub hPosInt hNegInt]
  congr with t
  symm
  exact apply_eq_jordanDifference ψ (g.continuous.measurable measurableSet_Ici)

/-- Shifting a bounded-continuous test by a constant shifts the signed
weak integral by the signed mass of the whole space. -/
private theorem weakIntegral_const_sub
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ψ : SignedMeasure E) (f : E →ᵇ ℝ) (c : ℝ) :
    weakIntegral (BoundedContinuousFunction.const E c - f) ψ =
      ψ Set.univ * c - weakIntegral f ψ := by
  -- Proof comment: expand both Jordan integrals with the finite-measure constant-subtraction
  -- formula and then identify the resulting mass difference with `ψ univ`.
  have hPos :
      ∫ x, (BoundedContinuousFunction.const E c - f) x ∂ψ.toJordanDecomposition.posPart =
        ψ.toJordanDecomposition.posPart.real Set.univ • c -
          ∫ x, f x ∂ψ.toJordanDecomposition.posPart := by
    simp [integral_sub (integrable_const c) (f.integrable _)]
  have hNeg :
      ∫ x, (BoundedContinuousFunction.const E c - f) x ∂ψ.toJordanDecomposition.negPart =
        ψ.toJordanDecomposition.negPart.real Set.univ • c -
          ∫ x, f x ∂ψ.toJordanDecomposition.negPart := by
    simp [integral_sub (integrable_const c) (f.integrable _)]
  rw [weakIntegral, weakIntegral, hPos, hNeg]
  have huniv :
      ψ Set.univ =
        ψ.toJordanDecomposition.posPart.real Set.univ -
          ψ.toJordanDecomposition.negPart.real Set.univ :=
    apply_eq_jordanDifference ψ MeasurableSet.univ
  simp [smul_eq_mul, huniv]
  ring

/-- Integrating a bounded continuous real-valued test against a difference of signed measures
is the difference of its integrals. -/
theorem weakIntegral_sub
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : E →ᵇ ℝ) (ψ η : SignedMeasure E) :
    weakIntegral f (ψ - η) = weakIntegral f ψ - weakIntegral f η := by
  let R : ℝ := ‖f‖
  let g : E →ᵇ ℝ := BoundedContinuousFunction.const E R - f
  have hg_nonneg : ∀ x : E, 0 ≤ g x := by
    intro x
    dsimp [g, R]
    have hfx : f x ≤ ‖f‖ := by
      exact (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    change 0 ≤ ‖f‖ - f x
    exact sub_nonneg.mpr hfx
  have hg_sub :
      weakIntegral g (ψ - η) = weakIntegral g ψ - weakIntegral g η := by
    rw [weakIntegral_eq_integral_superlevelApply (ψ - η) g hg_nonneg,
      weakIntegral_eq_integral_superlevelApply ψ g hg_nonneg,
      weakIntegral_eq_integral_superlevelApply η g hg_nonneg]
    have hψInt : Integrable (fun t : ℝ ↦ ψ {x : E | t ≤ g x})
        (volume.restrict (Set.Ioc 0 ‖g‖)) :=
      integrable_superlevelApply ψ g
    have hηInt : Integrable (fun t : ℝ ↦ η {x : E | t ≤ g x})
        (volume.restrict (Set.Ioc 0 ‖g‖)) :=
      integrable_superlevelApply η g
    have hEq :
        (fun t : ℝ ↦ (ψ - η) {x : E | t ≤ g x}) =
          fun t : ℝ ↦ ψ {x : E | t ≤ g x} - η {x : E | t ≤ g x} := by
      ext t
      rw [sub_apply]
    rw [hEq, integral_sub hψInt hηInt]
  have hsub :
      weakIntegral f (ψ - η) =
        (ψ - η) Set.univ * R - weakIntegral g (ψ - η) := by
    have hconst := weakIntegral_const_sub (ψ - η) f R
    linarith
  have hψ :
      weakIntegral f ψ = ψ Set.univ * R - weakIntegral g ψ := by
    have hconst := weakIntegral_const_sub ψ f R
    linarith
  have hη :
      weakIntegral f η = η Set.univ * R - weakIntegral g η := by
    have hconst := weakIntegral_const_sub η f R
    linarith
  -- Proof comment: reduce the general test to a nonnegative one, use the outer-integral formula
  -- there, and then expand the constant-shift correction terms.
  calc
    weakIntegral f (ψ - η)
      = (ψ Set.univ - η Set.univ) * R - (weakIntegral g ψ - weakIntegral g η) := by
          rw [hsub, sub_apply, hg_sub]
    _ = (ψ Set.univ * R - weakIntegral g ψ) - (η Set.univ * R - weakIntegral g η) := by ring
    _ = weakIntegral f ψ - weakIntegral f η := by rw [hψ, hη]

/-- Uniform total-variation boundedness and convergence on every measurable set imply
weak convergence of signed measures against bounded continuous real-valued tests. -/
theorem weaklyConvergesTo_of_bounded_setwise_tendsto
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {φs : ℕ → SignedMeasure E} {φ : SignedMeasure E}
    (h_bdd :
      ∃ C : ℝ, ∀ n, SignedMeasure.totalVariationNorm E (φs n) ≤ C)
    (h_setwise :
      ∀ A : Set E, MeasurableSet A →
        Tendsto (fun n ↦ φs n A) atTop (𝓝 (φ A))) :
    weaklyConvergesTo φs φ := by
  rcases h_bdd with ⟨C, hC⟩
  let C0 : ℝ := max C 0
  have hC0_nonneg : 0 ≤ C0 := le_max_right _ _
  have hC0_bound : ∀ n, SignedMeasure.totalVariationNorm E (φs n) ≤ C0 := by
    intro n
    exact (hC n).trans (le_max_left _ _)
  let ψs : ℕ → SignedMeasure E := fun n ↦ φs n - φ
  have hψ_setwise :
      ∀ A : Set E, MeasurableSet A →
        Tendsto (fun n ↦ ψs n A) atTop (𝓝 0) := by
    intro A hA
    -- Proof comment: subtract the constant limit measure to reduce to convergence on measurable
    -- sets toward `0`.
    have hA_tendsto :
        Tendsto (fun n ↦ φs n A - φ A) atTop (𝓝 0) := by
      simpa using
        (h_setwise A hA).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ φ A) atTop (𝓝 (φ A)))
    simpa [ψs, sub_apply] using hA_tendsto
  have hφ_bound :
      ∀ A : Set E, MeasurableSet A → |φ A| ≤ C0 := by
    intro A hA
    have hmem : φ A ∈ Set.Icc (-C0) C0 := by
      refine isClosed_Icc.mem_of_tendsto (h_setwise A hA) ?_
      exact Filter.Eventually.of_forall fun n ↦ by
        have hAbs :
            |φs n A| ≤ C0 :=
          (SignedMeasure.abs_apply_le_totalVariationNorm hA (φs n)).trans (hC0_bound n)
        simpa [Set.mem_Icc, abs_le] using hAbs
    simpa [Set.mem_Icc, abs_le] using hmem
  have hweakZero : weaklyConvergesTo ψs 0 := by
    refine weaklyConvergesTo_zero_iff ψs |>.2 ?_
    intro f
    let R : ℝ := ‖f‖
    let g : E →ᵇ ℝ := BoundedContinuousFunction.const E R - f
    have hg_nonneg : ∀ x : E, 0 ≤ g x := by
      intro x
      dsimp [g, R]
      have hfx : f x ≤ ‖f‖ := by
        exact (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      change 0 ≤ ‖f‖ - f x
      exact sub_nonneg.mpr hfx
    let I : Set ℝ := Set.Ioc 0 ‖g‖
    have hDom :
        ∀ n, ∀ᵐ t ∂(volume.restrict I), ‖ψs n {x : E | t ≤ g x}‖ ≤ 2 * C0 := by
      intro n
      exact Filter.Eventually.of_forall fun t ↦ by
        have hA : MeasurableSet {x : E | t ≤ g x} :=
          g.continuous.measurable measurableSet_Ici
        have hφsn :
            |φs n {x : E | t ≤ g x}| ≤ C0 :=
          (SignedMeasure.abs_apply_le_totalVariationNorm hA (φs n)).trans (hC0_bound n)
        have hφA : |φ {x : E | t ≤ g x}| ≤ C0 := hφ_bound _ hA
        calc
          ‖ψs n {x : E | t ≤ g x}‖ =
              |φs n {x : E | t ≤ g x} - φ {x : E | t ≤ g x}| := by
                simp [ψs, sub_apply, Real.norm_eq_abs]
          _ ≤ |φs n {x : E | t ≤ g x}| + |φ {x : E | t ≤ g x}| := abs_sub _ _
          _ ≤ C0 + C0 := add_le_add hφsn hφA
          _ = 2 * C0 := by ring
    have hOuter :
        Tendsto
          (fun n ↦ ∫ t, ψs n {x : E | t ≤ g x} ∂(volume.restrict I))
          atTop
          (𝓝 (∫ t, (0 : ℝ) ∂(volume.restrict I))) := by
      -- Route correction: instead of the earlier finite-range quantizer route, use the imported
      -- layer-cake formula to rewrite the signed weak integral as an outer integral of superlevel
      -- set masses, where dominated convergence applies directly.
      exact MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ ↦ 2 * C0)
        (fun n ↦ aestronglyMeasurable_superlevelApply (ψs n) g)
        (integrable_const (2 * C0))
        hDom
        (Filter.Eventually.of_forall fun t ↦
          hψ_setwise {x : E | t ≤ g x} (g.continuous.measurable measurableSet_Ici))
    have hg_zero :
        Tendsto (fun n ↦ weakIntegral g (ψs n)) atTop (𝓝 0) := by
      refine (tendsto_congr' <| Filter.Eventually.of_forall fun n ↦
        weakIntegral_eq_integral_superlevelApply (ψs n) g hg_nonneg).2 ?_
      simpa [I] using hOuter
    have huniv_zero :
        Tendsto (fun n ↦ ψs n Set.univ * R) atTop (𝓝 0) := by
      simpa [R] using (hψ_setwise Set.univ MeasurableSet.univ).mul_const ‖f‖
    have hshift :
        Tendsto
          (fun n ↦ weakIntegral (BoundedContinuousFunction.const E R - f) (ψs n))
          atTop (𝓝 0) := hg_zero
    -- Proof comment: subtract the constant shift back off using the signed mass of `univ`.
    have hrew :
        (fun n ↦ weakIntegral f (ψs n)) =
          fun n ↦ ψs n Set.univ * R -
            weakIntegral (BoundedContinuousFunction.const E R - f) (ψs n) := by
      funext n
      have hconst :=
        weakIntegral_const_sub (ψs n) f R
      linarith
    rw [hrew]
    simpa using huniv_zero.sub hshift
  -- Proof comment: the original sequence converges to `φ` once the difference sequence converges
  -- weakly to `0`.
  refine weaklyConvergesTo_iff.2 ?_
  intro f
  have htest :
      Tendsto (fun n ↦ weakIntegral f (ψs n)) atTop (𝓝 0) :=
    (weaklyConvergesTo_zero_iff ψs).1 hweakZero f
  have hdiff :
      Tendsto (fun n ↦ weakIntegral f (φs n) - weakIntegral f φ) atTop (𝓝 0) := by
    refine (tendsto_congr' <| Filter.Eventually.of_forall fun n ↦ ?_).2 htest
    symm
    simpa [ψs] using weakIntegral_sub f (φs n) φ
  have hsum :
      Tendsto
        (fun n ↦ (weakIntegral f (φs n) - weakIntegral f φ) + weakIntegral f φ)
        atTop
        (𝓝 (0 + weakIntegral f φ)) :=
    hdiff.add tendsto_const_nhds
  convert hsum using 1
  · ext n
    ring
  · ring


end General

end MeasureTheory.SignedMeasure

namespace MeasureTheory.Measure

/-- Distinct Dirac masses are mutually singular. -/
lemma mutuallySingular_dirac_dirac_of_ne {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {x y : E} (hxy : x ≠ y) :
    (Measure.dirac x).MutuallySingular (Measure.dirac y) := by
  refine ⟨{x}ᶜ, (MeasurableSet.singleton x).compl, ?_, ?_⟩
  · simp
  · have hyx : y ∉ ({x} : Set E) := by simpa using hxy.symm
    simp [Measure.dirac_apply', hyx]

end MeasureTheory.Measure

namespace MeasureTheory.SignedMeasure

section Dirac

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The Jordan decomposition of a difference of distinct Dirac masses
is given by the two Dirac measures themselves. -/
def diracDifferenceJordanDecomposition (x y : E) (hxy : x ≠ y) : JordanDecomposition E where
  posPart := Measure.dirac x
  negPart := Measure.dirac y
  mutuallySingular := Measure.mutuallySingular_dirac_dirac_of_ne hxy

/-- The Jordan decomposition of a difference of distinct Dirac masses has those masses
as its positive and negative parts, respectively. -/
lemma toJordanDecomposition_diracDifference {x y : E} (hxy : x ≠ y) :
    ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure).toJordanDecomposition =
      diracDifferenceJordanDecomposition x y hxy := by
  -- Compare the canonical Jordan decomposition from `JordanSub` with the explicit Dirac pair.
  calc
    ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure).toJordanDecomposition =
        Measure.jordanDecompositionOfToSignedMeasureSub (Measure.dirac x) (Measure.dirac y) := by
          simp
    _ = diracDifferenceJordanDecomposition x y hxy := by
      apply JordanDecomposition.toSignedMeasure_injective
      calc
        (Measure.jordanDecompositionOfToSignedMeasureSub
            (Measure.dirac x) (Measure.dirac y)).toSignedMeasure =
            (Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure := by
              simpa using
                (Measure.jordanDecompositionOfToSignedMeasureSub_toSignedMeasure
                  (μ := Measure.dirac x) (ν := Measure.dirac y))
        _ = (diracDifferenceJordanDecomposition x y hxy).toSignedMeasure := by
          simp [diracDifferenceJordanDecomposition, JordanDecomposition.toSignedMeasure]

/-- The weak integral against a real multiple of a difference of two Dirac masses is that
multiple of the difference of the two test-function values. -/
theorem weakIntegral_smul_diracDifference [MetricSpace E] (f : E →ᵇ ℝ) (C : ℝ) (x y : E) :
    weakIntegral f (C • ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure)) =
      C * (f x - f y) := by
  by_cases hxy : x = y
  · subst y
    simp [weakIntegral, toJordanDecomposition_zero]
  by_cases hC : 0 ≤ C
  · rw [weakIntegral_apply, toJordanDecomposition_smul_real, toJordanDecomposition_diracDifference hxy,
      JordanDecomposition.real_smul_posPart_nonneg _ C hC,
      JordanDecomposition.real_smul_negPart_nonneg _ C hC]
    simp [diracDifferenceJordanDecomposition, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ hC, mul_sub]
  · have hneg := lt_of_not_ge hC
    have hnonneg := neg_nonneg.mpr hneg.le
    rw [weakIntegral_apply, toJordanDecomposition_smul_real, toJordanDecomposition_diracDifference hxy,
      JordanDecomposition.real_smul_posPart_neg _ C hneg,
      JordanDecomposition.real_smul_negPart_neg _ C hneg]
    simp [diracDifferenceJordanDecomposition, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ hnonneg] <;> ring

end Dirac

end MeasureTheory.SignedMeasure
