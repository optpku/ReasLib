/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InnerProductSpace.GramLeftInverse
public import ReasLib.Optimization.EqualityConstrained.SQP
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual estimates for equality-constrained SQP directions

For a minimizing feasible direction, stationarity in tangent directions
controls the error after subtracting the normal-equation multiplier.
Null-space coercivity gives a lower bound for the full quadratic form
up to a multiple of the squared constraint residual. The quadratic
operator need not be self-adjoint.
-/

public section

namespace isSqpSubproblemSolution

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g d : E} {B : E →L[ℝ] E} {A : F →L[ℝ] E} {c : F}

/-- First-order necessary condition on feasible lines, with the symmetric
part of the operator written as two pairings. -/
theorem tangent_stationarity (h : isSqpSubproblemSolution g B A c d)
    {v : E} (hv : adjoint A v = 0) :
    inner ℝ g v + (inner ℝ d (B v) + inner ℝ v (B d)) / 2 = 0 := by
  let a := inner ℝ g v + (inner ℝ d (B v) + inner ℝ v (B d)) / 2
  let b := inner ℝ v (B v) / 2
  let f := fun t : ℝ => t * a + t^2 * b
  have hm : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have ht := h.objective_le (d + t • v) (by
      rw [satisfiesSqpLinearizedConstraints,map_add,map_smul,hv,smul_zero,add_zero]
      exact h.feasible)
    simp only [sqpSubproblemObjective,map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right] at ht
    change f 0 ≤ f t
    unfold f a b
    linarith only [ht]
  have hf : HasDerivAt f a 0 := by
    convert! (((hasDerivAt_id' (0 : ℝ)).mul_const a).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const b)) using 1
    norm_num
  exact hm.hasDerivAt_eq_zero hf

omit [CompleteSpace E] in
private theorem pairing_le {M : ℝ} (hB : ‖B‖ ≤ M) (x y : E) :
    inner ℝ x (B y) ≤ M * ‖x‖ * ‖y‖ := by
  have h := (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  calc
    _ ≤ ‖x‖ * ‖B y‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖x‖ * (M * ‖y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

private theorem normal_component
    (h : isSqpSubproblemSolution g B A c d) (hinj : Function.Injective A)
    {R : ℝ} (hR : ‖A.gramLeftInverse‖ ≤ R) :
    ∃ z : E, adjoint A (d-z) = 0 ∧ inner ℝ (d-z) z = 0 ∧
      inner ℝ g z = -inner ℝ (A.gramLeftInverse g) c ∧ ‖z‖ ≤ R * ‖c‖ := by
  let z := adjoint A.gramLeftInverse (-c)
  have hv : adjoint A (d-z) = 0 := by
    rw [map_sub,show adjoint A d = -c from h.feasible,
      show adjoint A z = -c from adjoint_gramLeftInverse_apply hinj _,sub_self]
  refine ⟨z,hv,?_,?_,?_⟩
  · have he : A.gramLeftInverse (d-z) = 0 := by
      rw [gramLeftInverse,comp_apply,hv,map_zero]
    exact (adjoint_inner_right A.gramLeftInverse (d-z) (-c)).trans (by rw [he,inner_zero_left])
  · exact (adjoint_inner_right A.gramLeftInverse g (-c)).trans (inner_neg_right _ _)
  · have hb := (adjoint A.gramLeftInverse).le_opNorm (-c)
    rw [LinearIsometryEquiv.norm_map,norm_neg] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

/-- The directional derivative corrected by the least-squares multiplier
equals minus the full quadratic form up to a bilinear residual error. -/
theorem linear_part_le
    (h : isSqpSubproblemSolution g B A c d) (hinj : Function.Injective A)
    {M R : ℝ} (hB : ‖B‖ ≤ M) (hR : ‖A.gramLeftInverse‖ ≤ R) :
    inner ℝ g d + inner ℝ (A.gramLeftInverse g) c ≤
      -inner ℝ d (B d) + M * R * ‖d‖ * ‖c‖ := by
  obtain ⟨z,hv,_,hg,hz⟩ := h.normal_component hinj hR
  have hs := h.tangent_stationarity hv
  rw [map_sub,inner_sub_right,inner_sub_right,inner_sub_left,hg] at hs
  have hM := le_trans (norm_nonneg _) hB
  have hmul := mul_le_mul_of_nonneg_left hz (mul_nonneg hM (norm_nonneg d))
  linarith only [hs,pairing_le hB d z,pairing_le hB z d,hmul]

private theorem young {M δ s t : ℝ} (hδ : 0 < δ) :
    2 * M * s * t ≤ δ / 2 * s^2 + (2 * M^2 / δ) * t^2 := by
  apply (mul_le_mul_iff_right₀ hδ).mp
  rw [mul_add δ,← mul_assoc δ (2 * M^2 / δ),mul_div_cancel₀ _ hδ.ne']
  linarith only [sq_nonneg (δ*s - 2*M*t)]

/-- Uniform positive curvature on the null space implies coercivity up to
a squared residual, with an explicit constant. -/
theorem quadratic_part_ge
    (h : isSqpSubproblemSolution g B A c d) (hinj : Function.Injective A)
    {M R δ : ℝ} (hB : ‖B‖ ≤ M) (hR : ‖A.gramLeftInverse‖ ≤ R) (hδ : 0 < δ)
    (hc : ∀ v, adjoint A v = 0 → δ * ‖v‖^2 ≤ inner ℝ v (B v)) :
    δ / 2 * ‖d‖^2 - (δ + M + 2 * M^2 / δ) * R^2 * ‖c‖^2 ≤ inner ℝ d (B d) := by
  obtain ⟨z,hv,ho,_,hz⟩ := h.normal_component hinj hR
  have hn := norm_add_sq_real (d-z) z
  rw [sub_add_cancel,ho,mul_zero,add_zero] at hn
  have hs := hc _ hv
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at hs
  have hM := le_trans (norm_nonneg _) hB
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (show 0 ≤ δ + M + 2 * M^2 / δ by positivity)
  have hp := pairing_le hB (-d) z
  have hq := pairing_le hB (-z) d
  rw [inner_neg_left,norm_neg] at hp hq
  linarith only [hs,congrArg (fun y => δ*y) hn,hp,hq,pairing_le hB z z,young (M := M) (s := ‖d‖) (t := ‖z‖) hδ,hmul]

/-- At a feasible stationary point every minimizing step is zero when
the quadratic form is strictly positive on the null space. -/
theorem eq_zero_of_stationary
    (h : isSqpSubproblemSolution g B A c d) (hc : c = 0)
    {y : F} (hg : g = A y)
    (hpos : ∀ v, adjoint A v = 0 → v ≠ 0 → 0 < inner ℝ v (B v)) :
    d = 0 := by
  have hv : adjoint A d = 0 := by rw [show adjoint A d = -c from h.feasible,hc,neg_zero]
  have hs := h.tangent_stationarity hv
  rw [hg,← adjoint_inner_right,hv,inner_zero_right] at hs
  by_contra hne
  linarith only [hs,hpos _ hv hne]

end isSqpSubproblemSolution
