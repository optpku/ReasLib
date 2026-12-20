/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Real Lp pairings in the weak-star dual

The real multiplication pairing is norm nonincreasing for conjugate exponents.
The closure of the image of a norm closed ball under this pairing is weak-star compact.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : ENNReal)
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

namespace ContinuousLinearMap

/-- The operator norm of the functional obtained by pairing a real `Lp` element with
elements at the Hölder conjugate exponent is bounded by the norm of that element. -/
lemma norm_mul_lpPairing_le (f : Lp ℝ p μ) :
    ‖((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f)‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro g
  let fg := (ContinuousLinearMap.mul ℝ ℝ).holder
    (μ := μ) (p := p) (q := q) (r := (1 : ENNReal)) f g
  calc
    ‖((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f) g‖ = ‖L1.integralCLM fg‖ := rfl
    _ ≤ ‖fg‖ := by
      refine (ContinuousLinearMap.le_opNorm (L1.integralCLM (E := ℝ) (μ := μ)) fg).trans ?_
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (L1.norm_Integral_le_one (E := ℝ) (μ := μ)) (norm_nonneg fg)
    _ ≤ ‖(ContinuousLinearMap.mul ℝ ℝ)‖ * ‖f‖ * ‖g‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le
        (B := ContinuousLinearMap.mul ℝ ℝ) (r := (1 : ENNReal)) f g
    _ ≤ 1 * ‖f‖ * ‖g‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
    _ = ‖f‖ * ‖g‖ := by rw [one_mul]

end ContinuousLinearMap

namespace MeasureTheory.Lp

/-- The real multiplication pairing sends the zero-centered norm closed ball into the
weak-star dual ball of the same radius at the Hölder conjugate exponent. -/
lemma mulLpPairing_image_closedBall_subset (C : ℝ) :
    (fun f : Lp ℝ p μ ↦
      StrongDual.toWeakDual ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f)) ''
      Metric.closedBall (0 : Lp ℝ p μ) C ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ q μ)) C := by
  rintro _ ⟨f, hf, rfl⟩
  have hf_norm : ‖f‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
  simpa [Metric.mem_closedBall, dist_zero_right] using
    (ContinuousLinearMap.norm_mul_lpPairing_le μ p q f).trans hf_norm

/-- The weak-star closure of the image of a zero-centered real `Lp` norm closed ball
under the multiplication pairing with the conjugate `Lp` space is compact. -/
lemma isCompact_closure_mulLpPairing_image_closedBall (C : ℝ) :
    IsCompact (closure
      ((fun f : Lp ℝ p μ ↦
        StrongDual.toWeakDual ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f)) ''
        Metric.closedBall (0 : Lp ℝ p μ) C)) := by
  -- Banach–Alaoglu makes the containing weak-star closed ball compact.
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ q μ)) C).of_isClosed_subset
    isClosed_closure
    (closure_minimal (mulLpPairing_image_closedBall_subset μ p q C)
      (WeakDual.isClosed_closedBall (0 : StrongDual ℝ (Lp ℝ q μ)) C))

/-- The real multiplication pairing viewed as a map from weak `Lp` into the
weak-star dual of the Hölder conjugate `Lp` space. -/
@[expose] def weakMulPairing : WeakSpace ℝ (Lp ℝ p μ) → WeakDual ℝ (Lp ℝ q μ) :=
  fun x ↦ StrongDual.toWeakDual
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q ((toWeakSpace ℝ (Lp ℝ p μ)).symm x))

/-- Taking the image under the weak multiplication pairing after passing to the
weak topology gives the usual multiplication-pairing image in the weak-star dual. -/
lemma weakMulPairing_image_toWeakSpace (s : Set (Lp ℝ p μ)) :
    weakMulPairing μ p q '' (toWeakSpace ℝ (Lp ℝ p μ) '' s) =
      (fun f : Lp ℝ p μ ↦
        StrongDual.toWeakDual ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f)) '' s := by
  rw [Set.image_image]
  simp only [weakMulPairing, LinearEquiv.symm_apply_apply]

end MeasureTheory.Lp
