/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation
public import ReasLib.Analysis.Distribution.TotalVariation.Approximation
public import ReasLib.MeasureTheory.Function.Lp
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weak lower semicontinuity of total variation

Total variation is lower semicontinuous for the weak topology on `L¹` because it
is the supremum of the pairings with fixed admissible divergence fields. This gives
a liminf inequality for weakly convergent `L¹` sequences. On a finite-measure domain
the continuous inclusion into `L¹` gives the corresponding inequality for weak
`Lᵖ` convergence with `1 ≤ p < ∞`.

The same supremum argument gives weak `L¹` lower semicontinuity for continuous dual
penalties vanishing at zero and for the smooth norm and Huber approximations.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

open MeasureTheory.Lp (inclusion inclusionContinuousLinear inclusionContinuousLinear_apply)

variable {d : ℕ}

/-- Each fixed admissible divergence pairing is lower semicontinuous as an `EReal`-valued
function on weak `L¹`. -/
private lemma totalVariationPairingOnWeakSpace_lowerSemicontinuous
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    LowerSemicontinuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        ((admissibleDivergencePairingL1CLM v
          ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) : EReal)) := by
  -- A continuous real-valued weak-space evaluation stays lower semicontinuous after casting to
  -- `EReal`.
  have hcont :
      Continuous
        (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
          admissibleDivergencePairingL1CLM v
            ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
    change Continuous (fun x : WeakBilin
      (topDualPairing ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).flip ↦
        admissibleDivergencePairingL1CLM v x)
    exact WeakBilin.eval_continuous
      (B := (topDualPairing ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).flip)
      (admissibleDivergencePairingL1CLM v)
  exact continuous_coe_real_ereal.comp_lowerSemicontinuous
    hcont.lowerSemicontinuous EReal.coe_strictMono.monotone

/-- The total variation on weak `L¹` is the supremum of its fixed admissible divergence
pairings. -/
private lemma totalVariationOnWeakSpace_eq_iSup
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
      totalVariation ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) =
      fun x ↦
        ⨆ v : AdmissibleTestField Ω,
          ((admissibleDivergencePairingL1CLM v
            ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) : EReal) := by
  -- Expand `totalVariation` to its defining supremum and rewrite each term through the CLM
  -- computation lemma.
  funext x
  rw [totalVariation_def, sSup_range]
  simp [admissibleDivergencePairingL1CLM_apply]

/-- Lower semicontinuity of `totalVariation` on the weak topology of the canonical `L¹(Ω)`
carrier. -/
theorem totalVariation_lowerSemicontinuous_weakL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    LowerSemicontinuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        totalVariation ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
  -- Rewrite `totalVariation` as an `iSup` of fixed-field pairings and use stability of lower
  -- semicontinuity under `iSup`.
  rw [totalVariationOnWeakSpace_eq_iSup]
  exact lowerSemicontinuous_iSup fun v =>
    totalVariationPairingOnWeakSpace_lowerSemicontinuous v

/-- Sequential weak-`L¹` liminf form of weak lower semicontinuity for `totalVariation`. -/
theorem totalVariation_le_liminf_of_tendsto_weakL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    (hf : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) (f n))
      Filter.atTop
      (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) g))) :
    totalVariation g ≤ Filter.liminf (fun n ↦ totalVariation (f n)) Filter.atTop := by
  let Φ : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) → EReal := fun x ↦
    totalVariation ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)
  -- Lower semicontinuity controls the neighborhood `liminf` at the weak limit point.
  have hsc :
      Φ (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) g) ≤
        Filter.liminf Φ
          (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) g)) :=
    (totalVariation_lowerSemicontinuous_weakL1 (Ω := Ω)).le_liminf
      (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) g)
  -- The sequence `liminf` dominates the neighborhood `liminf` along the convergent weak trajectory.
  have hcomp :
      Filter.liminf Φ
          (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) g)) ≤
        Filter.liminf
          (fun n ↦ Φ (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) (f n)))
          Filter.atTop :=
    hf.liminf_le_liminf_comp
  -- Unfold the weak-space functional only at the very end.
  exact (le_trans hsc hcomp).trans_eq (by simp [Φ])

/-- On a finite-measure open Euclidean domain, weak convergence in real `L^p` for
`1 ≤ p < ∞` implies the total-variation liminf inequality for the canonical `L¹` images. -/
theorem totalVariation_le_liminf_of_tendsto_weakLp
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact (1 ≤ p)] [Fact (p < (⊤ : ENNReal))]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {f : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) (f n))
      Filter.atTop
      (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) g))) :
    totalVariation (inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) g) ≤
      Filter.liminf
        (fun n ↦ totalVariation
          (inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) (f n)))
        Filter.atTop := by
  -- Transport the weak convergence through the continuous inclusion `L^p(Ω) → L¹(Ω)`.
  have htransport :
      Filter.Tendsto
        (fun n ↦
          WeakSpace.map
            (inclusionContinuousLinear (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out))
            (toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) (f n)))
        Filter.atTop
        (nhds
          (WeakSpace.map
            (inclusionContinuousLinear (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out))
            (toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) g))) :=
    ((WeakSpace.map (inclusionContinuousLinear (domainMeasure Ω)
      (show (1 : ENNReal) ≤ p from Fact.out))).continuous.tendsto _).comp hf
  have hweakL1 :
      Filter.Tendsto
        (fun n ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
          (inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) (f n)))
        Filter.atTop
        (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
          (inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) g))) := by
    have hmap (u : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        WeakSpace.map (inclusionContinuousLinear (domainMeasure Ω)
            (show (1 : ENNReal) ≤ p from Fact.out))
          (toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) u) =
        toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
          (inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) u) := by
      rfl
    simpa only [hmap] using htransport
  -- Finish with the already-proved weak-`L¹` liminf theorem.
  exact totalVariation_le_liminf_of_tendsto_weakL1 (Ω := Ω)
    (f := fun n ↦ inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) (f n))
    (g := inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) g) hweakL1

open scoped VariationalRegularization.Approximation

/-- For a continuous penalty vanishing at zero, the extended-real fixed-field integral is
continuous on weak `L¹(Ω)`. -/
private lemma approximateTotalVariation_fixedField_continuous_weakL1_of_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φStar)
    (hφ0 : φStar 0 = 0)
    (v : AdmissibleTestField Ω) :
    Continuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        (((∫ y,
              (-((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x y)) *
                admissibleDivergence v y -
                φStar (v.toTestFunction y)
              ∂domainMeasure Ω) : ℝ) : EReal)) := by
  -- Rewrite the fixed-field witness as a weakly continuous linear evaluation plus a constant.
  let C : ℝ := ∫ y, φStar (v.toTestFunction y) ∂domainMeasure Ω
  have hcontReal :
      Continuous
        (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
          -admissibleDivergencePairingL1CLM v
              ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x) - C) := by
    have heval : Continuous
        (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
          admissibleDivergencePairingL1CLM v
            ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
      change Continuous (fun x : WeakBilin
        (topDualPairing ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).flip ↦
          admissibleDivergencePairingL1CLM v x)
      exact WeakBilin.eval_continuous
        (B := (topDualPairing ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).flip)
        (admissibleDivergencePairingL1CLM v)
    exact heval.neg.sub continuous_const
  have hcontE :
      Continuous
        (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
          (((-admissibleDivergencePairingL1CLM v
                ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x) - C : ℝ) :
              EReal))) :=
    continuous_coe_real_ereal.comp hcontReal
  refine hcontE.congr ?_
  intro x
  simpa [C] using
    (congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
      (approximateTotalVariation_fixedField_eq hφ hφ0 v
        ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x))).symm

/-- A continuous dual penalty vanishing at zero gives a lower semicontinuous total-variation
approximation on weak `L¹(Ω)`. -/
lemma approximateTotalVariation_lowerSemicontinuous_weakL1_of_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φStar)
    (hφ0 : φStar 0 = 0) :
    LowerSemicontinuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        approximateTotalVariation φStar
          ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
  -- Expand the approximation functional as the supremum of the fixed-field witnesses.
  rw [show
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        approximateTotalVariation φStar
          ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) =
      (fun x ↦
        ⨆ v : AdmissibleTestField Ω,
          (((∫ y,
                (-((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x y)) *
                  admissibleDivergence v y -
                  φStar (v.toTestFunction y)
                ∂domainMeasure Ω) : ℝ) : EReal)) by
        funext x
        rw [approximateTotalVariation_eq_iSup]]
  exact lowerSemicontinuous_iSup fun v =>
    (approximateTotalVariation_fixedField_continuous_weakL1_of_zero hφ hφ0 v).lowerSemicontinuous

/-- For positive `β` on a finite-measure domain, the smooth approximation `J_β` is lower
semicontinuous on weak `L¹(Ω)`. -/
theorem smoothNormApproxTotalVariation_lowerSemicontinuous_weakL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β) :
    LowerSemicontinuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        J_β β ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
  -- the smooth penalty is not zero at the origin, so we prove continuity of
  -- each fixed witness directly from the finite-measure penalty integral.
  rw [show
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        J_β β ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) =
      (fun x ↦
        ⨆ v : AdmissibleTestField Ω,
          (((∫ y,
                (-((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x y)) *
                  admissibleDivergence v y +
                  β * Real.sqrt (1 - ‖v.toTestFunction y‖ ^ 2)
                ∂domainMeasure Ω) : ℝ) : EReal)) by
        funext x
        simp [smoothNormApproxTotalVariation_def, sSup_range]]
  exact lowerSemicontinuous_iSup fun v => by
    let C : ℝ := ∫ y, β * Real.sqrt (1 - ‖v.toTestFunction y‖ ^ 2) ∂domainMeasure Ω
    have hcontReal :
        Continuous
          (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
            -admissibleDivergencePairingL1CLM v
                ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x) + C) := by
      have heval : Continuous
          (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
            admissibleDivergencePairingL1CLM v
              ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
        change Continuous (fun x : WeakBilin
          (topDualPairing ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).flip ↦
            admissibleDivergencePairingL1CLM v x)
        exact WeakBilin.eval_continuous
          (B := (topDualPairing ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).flip)
          (admissibleDivergencePairingL1CLM v)
      exact heval.neg.add continuous_const
    have hcontE :
        Continuous
          (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
            (((-admissibleDivergencePairingL1CLM v
                  ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x) + C : ℝ) :
                EReal))) :=
      continuous_coe_real_ereal.comp hcontReal
    refine (hcontE.congr ?_).lowerSemicontinuous
    intro x
    simpa [C] using
      (congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
        (smoothNormApproxTotalVariation_fixedField_eq β hβ v
          ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x))).symm

/-- For positive `ε`, the Huber approximation `J_ε` is lower semicontinuous on weak `L¹(Ω)`. -/
theorem huberApproxTotalVariation_lowerSemicontinuous_weakL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (_hε : 0 < ε) :
    LowerSemicontinuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        J_ε ε ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)) := by
  -- The Huber penalty vanishes at `0`, so the generic zero-at-zero weak-lower-semicontinuity
  -- lemma applies unchanged.
  have hφ : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (ε / 2) * ‖y‖ ^ 2) := by
    continuity
  have hφ0 : (fun y : EuclideanSpace ℝ (Fin d) ↦ (ε / 2) * ‖y‖ ^ 2) 0 = 0 := by
    simp
  simpa [huberApproxTotalVariation_eq_approximateTotalVariation] using
    approximateTotalVariation_lowerSemicontinuous_weakL1_of_zero (Ω := Ω) hφ hφ0

end VariationalRegularization
