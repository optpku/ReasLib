/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian marginals without joint Gaussianity

A standard Gaussian variable and its product with an independent fair sign
each have standard Gaussian law. Their pair fails to have a Gaussian law
because the difference has an atom at zero and also has positive mass away
from zero. The construction uses a probability measure on `ℝ × Bool`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- There exists a probability measure on `ℝ × Bool` under which the first coordinate and
the first coordinate signed by the Boolean coordinate each have Gaussian law, while their
ordered pair has no Gaussian law. -/
theorem exists_gaussian_marginals_not_jointly_gaussian :
    ∃ P : ProbabilityMeasure (ℝ × Bool),
      HasGaussianLaw (fun ω : ℝ × Bool ↦ ω.1) (P : Measure (ℝ × Bool)) ∧
      HasGaussianLaw (fun ω ↦ if ω.2 then ω.1 else -ω.1) (P : Measure (ℝ × Bool)) ∧
      ¬ HasGaussianLaw (fun ω ↦ (ω.1, if ω.2 then ω.1 else -ω.1)) (P : Measure (ℝ × Bool)) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let Pm : Measure (ℝ × Bool) :=
    (1 / 2 : ℝ≥0∞) • μ.map (fun z ↦ (z, true)) +
      (1 / 2 : ℝ≥0∞) • μ.map (fun z ↦ (-z, false))
  -- The witness is a half-half mixture of the two Gaussian branches.
  have hPm_prob : IsProbabilityMeasure Pm := by
    refine ⟨?_⟩
    have hBranchPos : (Measure.map (fun z : ℝ ↦ (z, true)) (gaussianReal 0 1)) Set.univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp
    have hBranchNeg :
        (Measure.map (fun z : ℝ ↦ (-z, false)) (gaussianReal 0 1)) Set.univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp
    dsimp [Pm, μ]
    rw [hBranchPos, hBranchNeg]
    simpa using ENNReal.inv_two_add_inv_two
  let P : ProbabilityMeasure (ℝ × Bool) := ⟨Pm, hPm_prob⟩
  have hTrueSet : MeasurableSet {ω : ℝ × Bool | ω.2 = true} := by
    change MeasurableSet ((fun ω : ℝ × Bool ↦ ω.2) ⁻¹' ({true} : Set Bool))
    exact measurable_snd (MeasurableSet.singleton true)
  have hSignedMeas : Measurable (fun ω : ℝ × Bool ↦ if ω.2 then ω.1 else -ω.1) := by
    exact Measurable.ite hTrueSet measurable_fst measurable_fst.neg
  refine ⟨P, ?_, ?_, ?_⟩
  · have hFirstMap : Pm.map (fun ω : ℝ × Bool ↦ ω.1) = gaussianReal 0 1 := by
      -- The first projection sees `z` on one branch and `-z` on the other, so both laws agree.
      have hFirstCompPos :
          (fun ω : ℝ × Bool ↦ ω.1) ∘ (fun z : ℝ ↦ (z, true)) = fun z : ℝ ↦ z := by
        ext z
        rfl
      have hFirstCompNeg :
          (fun ω : ℝ × Bool ↦ ω.1) ∘ (fun z : ℝ ↦ (-z, false)) = fun z : ℝ ↦ -z := by
        ext z
        rfl
      have hId : (fun z : ℝ ↦ z) = id := rfl
      have hNegZero : Measure.map (fun z : ℝ ↦ -z) (gaussianReal 0 1) = gaussianReal 0 1 := by
        simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal)))
      dsimp [Pm]
      rw [Measure.map_add _ _ measurable_fst,
        Measure.map_smul (1 / 2 : ℝ≥0∞) measurable_fst.aemeasurable,
        Measure.map_smul (1 / 2 : ℝ≥0∞) measurable_fst.aemeasurable,
        Measure.map_map measurable_fst (by fun_prop),
        Measure.map_map measurable_fst (by fun_prop), hFirstCompPos, hFirstCompNeg, hId,
        Measure.map_id]
      dsimp [μ]
      rw [hNegZero, ← add_smul]
      have hHalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
        simpa using ENNReal.inv_two_add_inv_two
      rw [hHalf, one_smul]
    have hGaussianStd : IsGaussian (gaussianReal 0 1) := inferInstance
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    simpa [P, hFirstMap] using hGaussianStd
  · have hSignedMap : Pm.map (fun ω : ℝ × Bool ↦ if ω.2 then ω.1 else -ω.1) =
        gaussianReal 0 1 := by
      -- The signed coordinate is `z` on both branches by construction.
      have hSignedCompPos :
          (fun ω : ℝ × Bool ↦ if ω.2 then ω.1 else -ω.1) ∘
            (fun z : ℝ ↦ (z, true)) = fun z : ℝ ↦ z := by
        ext z
        simp
      have hSignedCompNeg :
          (fun ω : ℝ × Bool ↦ if ω.2 then ω.1 else -ω.1) ∘
            (fun z : ℝ ↦ (-z, false)) = fun z : ℝ ↦ z := by
        ext z
        simp
      dsimp [Pm]
      rw [Measure.map_add _ _ hSignedMeas,
        Measure.map_smul (1 / 2 : ℝ≥0∞) hSignedMeas.aemeasurable,
        Measure.map_smul (1 / 2 : ℝ≥0∞) hSignedMeas.aemeasurable,
        Measure.map_map hSignedMeas (by fun_prop), Measure.map_map hSignedMeas (by fun_prop),
        hSignedCompPos, hSignedCompNeg, ← add_smul]
      have hHalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
        simpa using ENNReal.inv_two_add_inv_two
      rw [hHalf, one_smul]
      have hMapId : Measure.map (fun z : ℝ ↦ z) μ = μ := by
        simp
      rw [hMapId]
    have hGaussianStd : IsGaussian (gaussianReal 0 1) := inferInstance
    refine ⟨hSignedMeas.aemeasurable, ?_⟩
    simpa [P, hSignedMap] using hGaussianStd
  · intro hPair
    have hPair' :
        HasGaussianLaw (fun ω : ℝ × Bool ↦ (ω.1, if ω.2 then ω.1 else -ω.1)) Pm := by
      simpa [P] using hPair
    have hSum :
        HasGaussianLaw (fun ω : ℝ × Bool ↦ ω.1 + if ω.2 then ω.1 else -ω.1) Pm := by
      -- A Gaussian pair stays Gaussian under the linear map `(x, y) ↦ x + y`.
      simpa using hPair'.fun_add
    let ν : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • μ.map (fun z ↦ z * (2 : ℝ))
    have hSumMap :
        Pm.map (fun ω : ℝ × Bool ↦ ω.1 + if ω.2 then ω.1 else -ω.1) = ν := by
      -- The sum is `0` on the reflected branch and `2z` on the unreflected branch.
      have hSumMeas : Measurable (fun ω : ℝ × Bool ↦ ω.1 + if ω.2 then ω.1 else -ω.1) := by
        exact measurable_fst.add hSignedMeas
      have hSumCompPos :
          (fun ω : ℝ × Bool ↦ ω.1 + if ω.2 then ω.1 else -ω.1) ∘
            (fun z : ℝ ↦ (z, true)) = fun z : ℝ ↦ z * (2 : ℝ) := by
        ext z
        simp
        ring
      have hSumCompNeg :
          (fun ω : ℝ × Bool ↦ ω.1 + if ω.2 then ω.1 else -ω.1) ∘
            (fun z : ℝ ↦ (-z, false)) = fun _ : ℝ ↦ 0 := by
        ext z
        simp
      dsimp [Pm]
      rw [Measure.map_add _ _ hSumMeas,
        Measure.map_smul (1 / 2 : ℝ≥0∞) hSumMeas.aemeasurable,
        Measure.map_smul (1 / 2 : ℝ≥0∞) hSumMeas.aemeasurable,
        Measure.map_map hSumMeas (by fun_prop), Measure.map_map hSumMeas (by fun_prop),
        hSumCompPos, hSumCompNeg, Measure.map_const]
      have hMuUniv : μ Set.univ = 1 := by
        dsimp [μ]
        simp
      rw [hMuUniv, smul_smul]
      simp [ν, add_comm]
    have hGaussianNu : IsGaussian ν := by
      rw [← hSumMap]
      exact hSum.isGaussian_map
    let vDouble : NNReal := NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg 2)
    have hDoubleMap :
        μ.map (fun z ↦ z * (2 : ℝ)) = gaussianReal 0 vDouble := by
      simpa [μ, vDouble] using gaussianReal_map_mul_const (μ := 0) (v := (1 : NNReal)) 2
    have hDoubleZero : μ.map (fun z ↦ z * (2 : ℝ)) ({0} : Set ℝ) = 0 := by
      rw [hDoubleMap]
      have hVDoubleNeZero : vDouble ≠ 0 := by
        intro h
        have hReal : ((vDouble : NNReal) : ℝ) = 0 := by
          exact congrArg (fun x : NNReal ↦ (x : ℝ)) h
        change (2 : ℝ) ^ 2 = 0 at hReal
        norm_num at hReal
      exact (nullSingletonClass_gaussianReal hVDoubleNeZero).measure_singleton 0
    have hNuZero : ν ({0} : Set ℝ) = (1 / 2 : ℝ≥0∞) := by
      -- The explicit atom at `0` comes from the reflected branch only.
      simp [ν, hDoubleZero, Measure.dirac_apply']
    obtain ⟨m, v, hν⟩ :
        ∃ (m : ℝ) (v : NNReal), ν = gaussianReal m v :=
      ⟨_, _, IsGaussian.eq_gaussianReal ν hGaussianNu⟩
    have hHalfNeZero : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
    have hHalfNeOne : (1 / 2 : ℝ≥0∞) ≠ 1 := by
      rw [one_div]
      exact ENNReal.one_half_lt_one.ne
    by_cases hv : v = 0
    · rw [hν, hv, gaussianReal_zero_var] at hNuZero
      rcases Measure.dirac_apply_eq_zero_or_one (a := m) (s := ({0} : Set ℝ)) with h | h
      · exact hHalfNeZero (hNuZero.symm.trans h)
      · exact hHalfNeOne (hNuZero.symm.trans h)
    · have hZero : gaussianReal m v ({0} : Set ℝ) = 0 :=
        (nullSingletonClass_gaussianReal hv).measure_singleton 0
      rw [hν] at hNuZero
      exact hHalfNeZero (hNuZero.symm.trans hZero)

end ProbabilityTheory
