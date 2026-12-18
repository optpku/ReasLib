/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Taylor
public import ReasLib.Analysis.Calculus.Gradient.Add
public import ReasLib.Analysis.Calculus.Gradient.SMul

/-!
# Real linear combinations of objectives with Lipschitz Hessians
-/

@[expose] public section

noncomputable section

namespace HasLipschitzContinuousHessian

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E]
  {f g : E → ℝ} {L K : NNReal}

/-- The two input bounds need not be optimal or equal. -/
theorem combination [NormedSpace ℝ E] (hf : f ∈ C22[L]) (hg : g ∈ C22[K])
    (a b : ℝ) : (fun x => a*f x+b*g x) ∈ C22[‖a‖₊*L+‖b‖₊*K] :=
  iff_taylor.mpr (taylorCoeffLipschitzClass.smul_add (α₁:=a) (α₂:=b) (taylor hf) (taylor hg))

variable [InnerProductSpace ℝ E] [CompleteSpace E]

theorem gradient_combination (hf : f ∈ C22[L]) (hg : g ∈ C22[K]) (a b : ℝ) :
    ∇ (fun x => a*f x+b*g x) = fun x => a • ∇ f x + b • ∇ g x := by
  funext x
  have h₁ := (hf.contDiff.differentiable (by norm_num) x).hasGradientAt
  have h₂ := (hg.contDiff.differentiable (by norm_num) x).hasGradientAt
  simpa using ((h₁.const_mul a).add (h₂.const_mul b)).gradient

theorem hessian_combination (hf : f ∈ C22[L]) (hg : g ∈ C22[K]) (a b : ℝ) (x : E) :
    hessian (fun y => a*f y+b*g y) x = a • hessian f x + b • hessian g x := by
  simp only [hessian_def,gradient_combination hf hg]
  have h₁ := (hf.contDiff.contDiffAt (x:=x)).differentiableAt_gradient_of_two.hasFDerivAt
  have h₂ := (hg.contDiff.contDiffAt (x:=x)).differentiableAt_gradient_of_two.hasFDerivAt
  exact ((h₁.const_smul a).add (h₂.const_smul b)).fderiv

end HasLipschitzContinuousHessian
