/-
Source: https://github.com/openai/math
-/

/- Adapted from the scalar and periodic mild Navier–Stokes proofs in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

/-! # Finite sums of drift operators -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace ReasLib

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity of a drift kernel formed from a finite family of gradient operators
and time-dependent multiplication operators. -/
theorem continuousOn_driftKernel_apply {S : Set ℝ} {H : ℝ → ι → E →L[ℝ] E}
    {B : ι → ℝ → E →L[ℝ] E}
    (hH : ∀ i, ContinuousOn (fun p : ℝ × E => H p.1 i p.2) (S ×ˢ univ))
    (hB : ∀ i, Continuous (B i)) :
    ContinuousOn (fun p : ℝ × ℝ × E => (-∑ i, (H p.1 i).comp (B i p.2.1)) p.2.2)
      (S ×ˢ univ) := by
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply]
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  have hmul : Continuous (fun p : ℝ × ℝ × E => B i p.2.1 p.2.2) :=
    ((hB i).comp continuous_snd.fst).clm_apply continuous_snd.snd
  exact (hH i).comp (continuous_fst.prodMk hmul).continuousOn
    (fun p hp => ⟨hp.1, mem_univ _⟩)

/-- A common time weight in the gradient bounds factors out of the finite drift sum. -/
theorem norm_driftKernel_apply_le {H B : ι → E →L[ℝ] E} {c b : ι → ℝ} {d : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hd : 0 ≤ d)
    (hH : ∀ i x, ‖H i x‖ ≤ c i * d * ‖x‖)
    (hB : ∀ i x, ‖B i x‖ ≤ b i * ‖x‖) (x : E) :
    ‖(-∑ i, (H i).comp (B i)) x‖ ≤ (∑ i, c i * b i) * d * ‖x‖ := by
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, norm_neg, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  calc
    ‖H i (B i x)‖ ≤ c i * d * ‖B i x‖ := hH i _
    _ ≤ c i * d * (b i * ‖x‖) := mul_le_mul_of_nonneg_left (hB i x) (mul_nonneg (hc i) hd)
    _ = _ := by ring

end ReasLib
