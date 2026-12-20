/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Pairing summable and bounded sequences

`lp.l1ToLInfDual` sends an absolutely summable real sequence `b` to the continuous
linear functional on bounded real sequences `x` given by `∑' n, x n * b n`.
The map is continuous and linear in `b` and is constructed using the Hölder pairing
for counting measure on `ℕ`. Evaluating the functional on the sequence that is `1`
at `n` and `0` elsewhere recovers `b n`.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal lp

noncomputable section

namespace lp

private theorem l1SequenceMemLp_count
    (b : lp (fun _ : ℕ ↦ ℝ) 1) :
    MemLp b 1 (Measure.count : Measure ℕ) := by
  rw [memLp_one_iff_integrable, integrable_count_iff]
  simpa using (lp.hasSum_norm (show 0 < (1 : ℝ≥0∞).toReal by norm_num) b).summable

private def l1SequenceToCountLp
    (b : lp (fun _ : ℕ ↦ ℝ) 1) :
    Lp ℝ 1 (Measure.count : Measure ℕ) :=
  (l1SequenceMemLp_count b).toLp b

private theorem l1SequenceToCountLp_apply
    (b : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    l1SequenceToCountLp b n = b n := by
  exact Measure.ae_count_iff.mp (MemLp.coeFn_toLp (l1SequenceMemLp_count b)) n

private theorem l1SequenceToCountLp_norm
    (b : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖l1SequenceToCountLp b‖ = ‖b‖ := by
  rw [l1SequenceToCountLp, Lp.norm_toLp,
    eLpNorm_one_eq_lintegral_enorm (l1SequenceMemLp_count b).aestronglyMeasurable,
    lintegral_count]
  rw [ENNReal.tsum_toReal_eq fun _ ↦ by simp]
  simpa using (lp.hasSum_norm (show 0 < (1 : ℝ≥0∞).toReal by norm_num) b).tsum_eq

private def l1SequenceToCountLpCLM :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] Lp ℝ 1 (Measure.count : Measure ℕ) :=
  (LinearMap.mkContinuous
      { toFun := l1SequenceToCountLp
        map_add' := fun b₁ b₂ ↦ by
          rw [l1SequenceToCountLp]
          exact (MemLp.toLp_congr (l1SequenceMemLp_count (b₁ + b₂))
            ((l1SequenceMemLp_count b₁).add (l1SequenceMemLp_count b₂)) Filter.EventuallyEq.rfl).trans
            (MemLp.toLp_add (l1SequenceMemLp_count b₁) (l1SequenceMemLp_count b₂))
        map_smul' := fun c b ↦ by
          rw [l1SequenceToCountLp]
          exact (MemLp.toLp_congr (l1SequenceMemLp_count (c • b))
            ((l1SequenceMemLp_count b).const_smul c) Filter.EventuallyEq.rfl).trans
            (MemLp.toLp_const_smul c (l1SequenceMemLp_count b)) }
      1 fun b ↦ by
        simpa [one_mul] using le_of_eq (l1SequenceToCountLp_norm b))

private theorem boundedSequenceMemLp_count
    (x : ℓ^∞(ℕ, ℝ)) :
    MemLp x ∞ (Measure.count : Measure ℕ) := by
  refine memLp_top_of_bound (measurable_of_countable fun n : ℕ ↦ x n).aestronglyMeasurable ‖x‖ ?_
  exact Filter.Eventually.of_forall fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n

private def boundedSequenceToCountLp
    (x : ℓ^∞(ℕ, ℝ)) :
    Lp ℝ ∞ (Measure.count : Measure ℕ) :=
  (boundedSequenceMemLp_count x).toLp x

private theorem boundedSequenceToCountLp_apply
    (x : ℓ^∞(ℕ, ℝ)) (n : ℕ) :
    boundedSequenceToCountLp x n = x n := by
  exact Measure.ae_count_iff.mp (MemLp.coeFn_toLp (boundedSequenceMemLp_count x)) n

private theorem boundedSequenceToCountLp_norm_le
    (x : ℓ^∞(ℕ, ℝ)) :
    ‖boundedSequenceToCountLp x‖ ≤ ‖x‖ := by
  rw [boundedSequenceToCountLp, Lp.norm_toLp,
    eLpNorm_exponent_top (boundedSequenceMemLp_count x).aestronglyMeasurable]
  calc
    ENNReal.toReal (eLpNormEssSup x (Measure.count : Measure ℕ))
      ≤ ENNReal.toReal (ENNReal.ofReal ‖x‖) := by
          apply ENNReal.toReal_mono (by simp)
          exact eLpNormEssSup_le_of_ae_bound <|
            Filter.Eventually.of_forall fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n
    _ = ‖x‖ := by simp

private def boundedSequenceToCountLpCLM :
    ℓ^∞(ℕ, ℝ) →L[ℝ] Lp ℝ ∞ (Measure.count : Measure ℕ) :=
  (LinearMap.mkContinuous
      { toFun := boundedSequenceToCountLp
        map_add' := fun x y ↦ by
          rw [boundedSequenceToCountLp]
          exact (MemLp.toLp_congr (boundedSequenceMemLp_count (x + y))
            ((boundedSequenceMemLp_count x).add (boundedSequenceMemLp_count y))
            Filter.EventuallyEq.rfl).trans
            (MemLp.toLp_add (boundedSequenceMemLp_count x) (boundedSequenceMemLp_count y))
        map_smul' := fun c x ↦ by
          rw [boundedSequenceToCountLp]
          exact (MemLp.toLp_congr (boundedSequenceMemLp_count (c • x))
            ((boundedSequenceMemLp_count x).const_smul c) Filter.EventuallyEq.rfl).trans
            (MemLp.toLp_const_smul c (boundedSequenceMemLp_count x)) }
      1 fun x ↦ by
        simpa [one_mul] using boundedSequenceToCountLp_norm_le x)

/-- The canonical pairing map sending an `ℓ¹` sequence to the corresponding continuous linear
functional on `ℓ^∞(ℕ, ℝ)` given by coefficientwise summation. -/
def l1ToLInfDual :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ (ℓ^∞(ℕ, ℝ)) :=
  (precompL (ℓ^∞(ℕ, ℝ)) ((mul ℝ ℝ).lpPairing (Measure.count : Measure ℕ) 1 ∞).flip
    boundedSequenceToCountLpCLM).comp
    l1SequenceToCountLpCLM

/-- Evaluating the canonical `ℓ¹`-pairing functional on a bounded sequence gives the expected
coefficientwise sum. -/
theorem l1ToLInfDual_apply
    (b : lp (fun _ : ℕ ↦ ℝ) 1) (x : ℓ^∞(ℕ, ℝ)) :
    l1ToLInfDual b x = ∑' n, x n * b n := by
  have h_integrable :
      Integrable (fun n : ℕ ↦ l1SequenceToCountLp b n * boundedSequenceToCountLp x n)
        (Measure.count : Measure ℕ) := by
    rw [← memLp_one_iff_integrable]
    exact (mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp (l1SequenceToCountLp b))
      (Lp.memLp (boundedSequenceToCountLp x))
  rw [l1ToLInfDual]
  change
    precompL (ℓ^∞(ℕ, ℝ)) ((mul ℝ ℝ).lpPairing (Measure.count : Measure ℕ) 1 ∞).flip
      boundedSequenceToCountLpCLM (l1SequenceToCountLpCLM b) x = ∑' n, x n * b n
  rw [ContinuousLinearMap.precompL_apply]
  rw [ContinuousLinearMap.flip_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  change ∫ n : ℕ, l1SequenceToCountLp b n * boundedSequenceToCountLp x n ∂(Measure.count : Measure ℕ) =
    ∑' n, x n * b n
  rw [integral_countable h_integrable]
  simp [l1SequenceToCountLp_apply, boundedSequenceToCountLp_apply, mul_comm]

/-- The `ℓ¹` pairing reads off coordinates on the standard basis vectors
of `ℓ^∞(ℕ, ℝ)`. -/
theorem l1ToLInfDual_apply_single
    (b : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    l1ToLInfDual b (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)) = b n := by
  have hsum :
      HasSum (fun m : ℕ ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)) m * b m) (b n) := by
    -- The standard basis vector leaves only the `n`th summand alive.
    convert (hasSum_ite_eq n (b n)) using 1
    ext m
    by_cases hm : m = n
    · subst hm
      simp [lp.single_apply]
    · simp [lp.single_apply, hm]
  rw [l1ToLInfDual_apply]
  exact hsum.tsum_eq

end lp
