/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separable objectives on a Hilbert product
-/

@[expose] public section

noncomputable section

namespace HilbertSum

open scoped RealInnerProductSpace Gradient
open InnerProductSpace WithLp

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  {f : E → ℝ} {g : F → ℝ}

/-- Sum of objectives acting on independent variables. -/
def separate (f : E → ℝ) (g : F → ℝ) (x : WithLp 2 (E × F)) := f x.fst + g x.snd

theorem regular (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (separate f g) :=
  (hf.comp (fstL 2 ℝ E F).contDiff).add (hg.comp (sndL 2 ℝ E F).contDiff)

variable [CompleteSpace E] [CompleteSpace F]

theorem gradient_separate (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∇ (separate f g) = fun x => toLp 2 (∇ f x.fst,∇ g x.snd) := by
  funext x
  have hd := ((hf.differentiable (by norm_num) x.fst).hasGradientAt.hasFDerivAt.comp x
    (fstL 2 ℝ E F).hasFDerivAt).add
      ((hg.differentiable (by norm_num) x.snd).hasGradientAt.hasFDerivAt.comp x
        (sndL 2 ℝ E F).hasFDerivAt)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hd

theorem hessian_separate (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x u : WithLp 2 (E × F)) :
    hessian (separate f g) x u =
      toLp 2 (hessian f x.fst u.fst, hessian g x.snd u.snd) := by
  have h₁ := (hf.contDiffAt (x:=x.fst)).differentiableAt_gradient_of_two.hasFDerivAt.comp
    x (fstL 2 ℝ E F).hasFDerivAt
  have h₂ := (hg.contDiffAt (x:=x.snd)).differentiableAt_gradient_of_two.hasFDerivAt.comp
    x (sndL 2 ℝ E F).hasFDerivAt
  have hd := (prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp x (h₁.prodMk h₂)
  simp only [hessian_def,gradient_separate hf hg]
  exact DFunLike.congr_fun hd.fderiv u

theorem quadratic {L : NNReal} (hf : f ∈ C22[L]) (x y u : E) :
    |⟪(hessian f x-hessian f y) u,u⟫| ≤ (L:ℝ)*‖x-y‖*‖u‖^2 := by
  rw [sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((hessian f x-hessian f y).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (HasLipschitzContinuousHessian.norm_sub_le hf x y) (norm_nonneg _))) (norm_nonneg _))

theorem lipschitz {L : NNReal} (hf : f ∈ C22[L]) (hg : g ∈ C22[L]) :
    separate f g ∈ C22[L] := by
  apply HasLipschitzContinuousHessian.of_contDiff_two_of_hessian_quadratic_sub_le
    (regular hf.contDiff hg.contDiff)
  intro x y u
  rw [sub_apply,hessian_separate hf.contDiff hg.contDiff,
    hessian_separate hf.contDiff hg.contDiff,prod_inner_apply,prod_norm_sq_eq_of_L2,mul_add]
  have hx : ‖x.fst-y.fst‖ ≤ ‖x-y‖ := norm_fst_le _ (x-y)
  have hy : ‖x.snd-y.snd‖ ≤ ‖x-y‖ := norm_snd_le _ (x-y)
  apply le_trans (abs_add_le _ _)
  apply add_le_add
  · exact (quadratic hf x.fst y.fst u.fst).trans (by gcongr)
  exact (quadratic hg x.snd y.snd u.snd).trans (by gcongr)

end HilbertSum
