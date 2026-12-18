/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Combination
public import ReasLib.Analysis.Calculus.Gradient.PowerDistance.Quadratic
public import ReasLib.Analysis.Convex.UniformConvexity.Witness
public import ReasLib.Analysis.Convex.UniformConvexity.PowerDistance
public import ReasLib.Analysis.Calculus.Gradient.PowerDistance.Cubic
public import ReasLib.Optimization.ConditionNumber.HigherOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preserving a minimizer while adding two degrees of uniform convexity
-/

@[expose] public section

noncomputable section

namespace CubicConditioning

open HasLipschitzContinuousHessian HasUniformConvexityParameterOfDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic term plus a cubic term with unit Hessian Lipschitz bound. -/
def penalty (z x : E) := 1*powerDistance 2 z x + 1/2*powerDistance 3 z x

theorem power_convex (z : E) {p : ℝ} (hp : 2 ≤ p) :
    ConvexOn ℝ Set.univ (powerDistance p z) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  apply ((uniformConvexOn_powerDistance hp z).2 hx hy ha hb hab).trans
  apply sub_le_self
  have h : 0 < p := by linarith
  apply mul_nonneg (mul_nonneg ha hb)
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _)

omit [InnerProductSpace ℝ E] in
theorem penalty_min (z : E) : IsMinOn (penalty z) Set.univ z := by
  intro x _
  change penalty z z ≤ penalty z x
  unfold penalty
  rw [powerDistance_apply,powerDistance_apply,powerDistance_apply,powerDistance_apply,
    sub_self,norm_zero]
  norm_num
  positivity

theorem penalty_two (z : E) :
    UniformConvexOn Set.univ (uniformConvexPowerModulus 1 2) (penalty z) := by
  have h := combine_witness (power_convex z (by norm_num : (2:ℝ) ≤ 3))
    (uniformConvexOn_powerDistance (le_refl (2:ℝ)) z)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1)
  rw [show penalty z = fun x => 1/2*powerDistance 3 z x+1*powerDistance 2 z x from
    funext fun x => add_comm _ _]
  simpa only [sub_self,Real.rpow_zero,one_mul] using h

theorem penalty_three (z : E) :
    UniformConvexOn Set.univ (uniformConvexPowerModulus (1/4) 3) (penalty z) := by
  have h := combine_witness (power_convex z (le_refl (2:ℝ)))
    (uniformConvexOn_powerDistance (by norm_num : (2:ℝ) ≤ 3) z)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [show (1:ℝ)/2*((1/2:ℝ)^(3-2:ℝ)) = 1/4 by norm_num] at h
  exact h

theorem penalty_convex (z : E) : ConvexOn ℝ Set.univ (penalty z) := by
  apply (penalty_two z).convexOn
  intro r
  change 0 ≤ 1/(2:ℝ)*1*r^(2:ℝ)
  rw [Real.rpow_two]
  positivity

variable [CompleteSpace E] {z : E} {f : E → ℝ} {a : ℝ}

theorem penalty_bound (z : E) : penalty z ∈ C22[1] := by
  have h := combination (QuadraticDistance.bound z) (powerDistance_three_mem_C22 z) 1 (1/2)
  rw [show ‖(1:ℝ)‖₊*0+‖(1/2:ℝ)‖₊*2=1 by
    apply NNReal.eq
    simp] at h
  exact h

def regularize (f : E → ℝ) (z : E) (a : ℝ) (x : E) :=
  (1-a)*f x+a*penalty z x

theorem regularized_bound (hf : f ∈ C22[1]) (ha : 0 ≤ a) (hu : a ≤ 1) :
    regularize f z a ∈ C22[1] := by
  have h := combination hf (penalty_bound z) (1-a) a
  rw [show ‖1-a‖₊*1+‖a‖₊*1=1 by
    apply NNReal.eq
    simp [Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hu)]] at h
  exact h

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem regularized_min (hz : IsMinOn f Set.univ z) (ha : 0 ≤ a) (hu : a ≤ 1) :
    IsMinOn (regularize f z a) Set.univ z := by
  intro x hx
  exact add_le_add (mul_le_mul_of_nonneg_left (hz hx) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (penalty_min z hx) ha)

omit [CompleteSpace E] in
theorem regularized_convex (hc : ConvexOn ℝ Set.univ f) (ha : 0 ≤ a) (hu : a ≤ 1) :
    ConvexOn ℝ Set.univ (regularize f z a) :=
  (hc.smul (sub_nonneg.mpr hu)).add ((penalty_convex z).smul ha)

/-- The certificates provide finite, strictly positive quadratic and cubic
parameters. The constants can tend to zero along the approximating family. -/
theorem regularized_class [Nontrivial E] (hf : f ∈ C22[1]) (hc : ConvexOn ℝ Set.univ f)
    (ha : 0 < a) (hu : a ≤ 1) : IsInFunctionClassF23 (regularize f z a) := by
  haveI h₂ : HasUniformConvexityParameterOfDegree 2 (penalty z) :=
    of_witness (by decide) zero_lt_one (by simpa using penalty_two z)
  haveI h₃ : HasUniformConvexityParameterOfDegree 3 (penalty z) :=
    of_witness (by decide) (by norm_num : (0:ℝ) < 1/4) (by simpa using penalty_three z)
  refine ⟨HasUniformConvexityParameterOfDegree.combine (p:=2) (g:=penalty z)
    (by decide) hc (sub_nonneg.mpr hu) ha,?_,?_⟩
  · exact HasUniformConvexityParameterOfDegree.combine (p:=3) (g:=penalty z)
      (by decide) hc (sub_nonneg.mpr hu) ha
  exact HasIteratedFDerivLipschitzConstantOfDegree.of_constant
    (taylor (regularized_bound (z:=z) hf ha.le hu))

theorem penalty_hessian (z x : E) :
    hessian (penalty z) x = ContinuousLinearMap.id ℝ E +
      (1/2:ℝ) • hessian (powerDistance 3 z) x := by
  unfold penalty
  rw [hessian_combination (QuadraticDistance.bound z) (powerDistance_three_mem_C22 z),
    one_smul,QuadraticDistance.hessian_eq]

theorem penalty_increment (z : E) {u : E} (hu : ‖u‖ = 1) :
    (hessian (penalty z) (z+u) - hessian (penalty z) z) u = u := by
  rw [penalty_hessian,penalty_hessian,hessian_powerDistance_three,hessian_powerDistance_three,
    add_sub_cancel_left,sub_self]
  simp [hu,smul_add,← add_smul]
  norm_num

/-- If the original Hessian realizes the bound on a unit radial segment,
the whole family has the same optimal Lipschitz constant. -/
theorem regularized_least (hf : f ∈ C22[1]) {u : E} (hu : ‖u‖ = 1)
    (he : (hessian f (z+u)-hessian f z) u = u) (ha : 0 ≤ a) (ht : a ≤ 1) :
    IsLeast {c : NNReal | regularize f z a ∈ C22[c]} 1 := by
  refine ⟨regularized_bound hf ha ht,?_⟩
  intro c hc
  have hh := HasLipschitzContinuousHessian.norm_sub_le (show regularize f z a ∈ C22[c] from hc) (z+u) z
  have hi : (hessian (regularize f z a) (z+u)-hessian (regularize f z a) z) u = u := by
    unfold regularize
    rw [hessian_combination hf (penalty_bound z),hessian_combination hf (penalty_bound z),
      add_sub_add_comm,← smul_sub,← smul_sub,add_apply,smul_apply,smul_apply,
      he,penalty_increment z hu,← add_smul,sub_add_cancel,one_smul]
  have h := ((hessian (regularize f z a) (z+u)-hessian (regularize f z a) z).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [hi,add_sub_cancel_left,hu,mul_one,mul_one] at h
  exact_mod_cast h

end CubicConditioning
