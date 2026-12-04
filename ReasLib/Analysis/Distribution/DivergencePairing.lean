/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Analysis.Distribution.AdmissibleDivergence

/-!
# Divergence pairings on open Euclidean domains

`admissibleDivergencePairing` integrates an `L¹` function against the divergence of an
admissible test field over the domain. The divergence lies in `L∞`, so the product is
integrable. Negating the function has the same effect as negating the test field.

For a fixed field the pairing is a continuous linear functional on `L¹`. Its
`EReal`-valued form is lower semicontinuous in the norm topology.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- The divergence pairing `∫_Ω f · div v` against an admissible test field. -/
@[expose]
def admissibleDivergencePairing
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) : ℝ :=
  ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω

/-- The defining integral formula for `admissibleDivergencePairing`. -/
theorem admissibleDivergencePairing_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing f v =
      ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω := rfl

/-- The product of an `L¹(Ω)` representative and the divergence of an admissible test field
is integrable on `Ω`. -/
lemma integrable_mul_admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Integrable (fun x ↦ f x * admissibleDivergence v x) (domainMeasure Ω) := by
  -- The `L¹` representative of `f` pairs integrably with the `L∞` divergence factor.
  have hf : MeasureTheory.MemLp (fun x ↦ f x) 1 (domainMeasure Ω) := by
    simpa using MeasureTheory.Lp.memLp f
  exact hf.integrable_mul (admissibleDivergenceMemLpTop v)

/-- Negating the scalar function in the divergence integral gives the pairing against
the negated admissible test field. -/
lemma integral_neg_mul_admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    (∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω) =
      admissibleDivergencePairing f v.negate := by
  -- Rewrite the negated divergence through `v.negate` and simplify the pointwise product.
  rw [admissibleDivergencePairing_def]
  simp [admissibleDivergence_negate, mul_comm]

/-- Pairing a negated `L¹(Ω)` input against an admissible field equals pairing the
original input against the negated field. -/
theorem admissibleDivergencePairing_neg_left
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing (-f) v = admissibleDivergencePairing f v.negate := by
  rw [admissibleDivergencePairing_def (-f) v, ← integral_neg_mul_admissibleDivergence f v]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_neg f] with x hx
  rw [hx, Pi.neg_apply]

/-- Pairing an `L¹(Ω)` function with the divergence of a fixed admissible test field
defines a continuous real linear functional on `L¹(Ω)`. -/
def admissibleDivergencePairingL1CLM
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) →L[ℝ] ℝ :=
  let divLp := (admissibleDivergenceMemLpTop v).toLp (admissibleDivergence v)
  ((ContinuousLinearMap.apply ℝ ℝ) divLp).comp
    (ContinuousLinearMap.lpPairing (μ := domainMeasure Ω) (p := (1 : ENNReal))
      (q := (⊤ : ENNReal)) (ContinuousLinearMap.mul ℝ ℝ))

/-- The fixed-test continuous linear functional evaluates to the integral divergence pairing. -/
theorem admissibleDivergencePairingL1CLM_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    admissibleDivergencePairingL1CLM v f = admissibleDivergencePairing f v := by
  rw [admissibleDivergencePairing_def, admissibleDivergencePairingL1CLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.MemLp.coeFn_toLp (admissibleDivergenceMemLpTop v)] with x hx
  simp [hx]

/-- For a fixed admissible test field, the signed divergence pairing cast to `EReal`
is lower semicontinuous in the strong `L¹(Ω)` topology. -/
theorem admissibleDivergencePairingL1CLM_lowerSemicontinuous
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    LowerSemicontinuous
      (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦
        (admissibleDivergencePairingL1CLM v f : EReal)) := by
  -- A continuous real-valued pairing remains lower semicontinuous after the `EReal` cast.
  exact continuous_coe_real_ereal.comp_lowerSemicontinuous
    (admissibleDivergencePairingL1CLM v).continuous.lowerSemicontinuous
    EReal.coe_strictMono.monotone

end VariationalRegularization
