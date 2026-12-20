/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import ReasLib.Algebra.Order.Ring.Abs
public import ReasLib.Analysis.Distribution.DivergencePairing
public import ReasLib.Analysis.Distribution.TotalVariation.Algebra
public import ReasLib.Analysis.Distribution.TotalVariation.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.BoundedSets
public import ReasLib.Analysis.Distribution.TotalVariation.Dual

/-!
# Distributional total variation on `L¹`

Total variation is the extended-real supremum of the divergence pairings
with compactly supported `C¹` vector fields bounded in norm by one.
It is lower semicontinuous for strong `L¹` convergence, subadditive, and
invariant under negation. The module also re-exports BV-bounded sets and
the penalized dual approximations.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- On `L¹(Ω)`, total variation is the pointwise extended-real supremum of the continuous
linear functionals given by signed divergence pairings with admissible test fields. -/
theorem totalVariation_eq_iSup
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦ totalVariation f) =
      fun f ↦ ⨆ v : AdmissibleTestField Ω, (admissibleDivergencePairingL1CLM v f : EReal) := by
  -- Expand the defining supremum and evaluate each continuous linear pairing.
  funext f
  rw [totalVariation_def, sSup_range]
  simp [admissibleDivergencePairingL1CLM_apply]

/-- Extended-real total variation is lower semicontinuous for the strong `L¹(Ω)` topology. -/
theorem totalVariation_lowerSemicontinuous
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    LowerSemicontinuous (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦ totalVariation f) := by
  -- Lower semicontinuity is preserved by the supremum of the fixed-field pairings.
  rw [totalVariation_eq_iSup]
  exact lowerSemicontinuous_iSup fun v ↦ admissibleDivergencePairingL1CLM_lowerSemicontinuous v

/-- If a sequence converges strongly in `L¹(Ω)`, the total variation of the limit is at most
the liminf of the total variations of its terms. -/
theorem lpTotalVariation_le_liminf_of_tendstoL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℕ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    (hu : Filter.Tendsto u Filter.atTop (nhds g)) :
    totalVariation g ≤ Filter.liminf (fun n ↦ totalVariation (u n)) Filter.atTop := by
  let Φ : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) → EReal := fun f ↦ totalVariation f
  -- Lower semicontinuity controls the neighborhood liminf at the strong limit point.
  have hsc :
      Φ g ≤ Filter.liminf Φ (nhds g) :=
    (totalVariation_lowerSemicontinuous (Ω := Ω)).le_liminf g
  -- The sequence liminf dominates the neighborhood liminf along the convergent trajectory.
  have hcomp :
      Filter.liminf Φ (nhds g) ≤ Filter.liminf (fun n ↦ Φ (u n)) Filter.atTop :=
    hu.liminf_le_liminf_comp
  simpa [Φ] using le_trans hsc hcomp

/-- The distributional total variation of `f` is the absolute difference of `f0` and `f1`
if every admissible divergence pairing is `(f0 - f1) * midpointValue v`, each
`midpointValue v` has absolute value at most one, and an admissible field attains
`Real.sign (f0 - f1)` under `midpointValue`. -/
theorem totalVariation_eq_abs_sub_of_pairing_eq_sub_mul
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (f0 f1 : ℝ)
    (midpointValue : AdmissibleTestField Ω → ℝ)
    (hpairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing f v = (f0 - f1) * midpointValue v)
    (hmidpoint_le_one : ∀ v : AdmissibleTestField Ω, |midpointValue v| ≤ 1)
    (v : AdmissibleTestField Ω)
    (hmidpoint_sign : midpointValue v = Real.sign (f0 - f1)) :
    totalVariation f = (↑(|f1 - f0|) : EReal) := by
  refine totalVariation_eq_of_pairing_upper_bound_and_attained f ?_ v ?_
  · intro w
    rw [hpairing w]
    exact EReal.coe_le_coe_iff.mpr
      (Real.sub_mul_le_abs_sub_of_abs_le_one f0 f1 (midpointValue w) (hmidpoint_le_one w))
  · rw [hpairing v, hmidpoint_sign, Real.sub_mul_sign_eq_abs_sub]


open scoped VariationalRegularization.Approximation

/-- The Huber approximation to total variation is nonnegative for every real parameter. -/
lemma huberApproxTotalVariation_nonneg
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    (0 : EReal) ≤ J_ε ε f := by
  -- The zero admissible field contributes the value `0` to the defining supremum of `J_ε`.
  rw [huberApproxTotalVariation_def]
  refine le_sSup ?_
  refine ⟨AdmissibleTestField.zero Ω, ?_⟩
  simp [AdmissibleTestField.zero_toTestFunction, AdmissibleTestField.divergence_zero]

end VariationalRegularization
