/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import ReasLib.Analysis.Calculus.Gradient.Comp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic
public section
noncomputable section
open Set
namespace WithLp
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {H : WithLp 2 (E × F) → ℝ} {l : NNReal}
/-- The first component of the product gradient is the first slice gradient. -/
theorem gradient_fst_eq_slice (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).fst = gradient (fun t => H (WithLp.toLp 2 (t,z.snd))) z.fst := by
  let J : E →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E F)
  have hJ : HasFDerivAt (fun x => WithLp.toLp 2 (x,z.snd)) J z.fst :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp z.fst
      (hasFDerivAt_prodMk_left z.fst z.snd)
  have hg := ((h z).hasGradientAt).comp_hasFDerivAt hJ
  have he : J.adjoint (gradient H z) = (gradient H z).fst := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (gradient H z) (WithLp.toLp 2 (u,0)) = _
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero, zero_add] <;> rfl
  simpa only [he, Function.comp_def] using hg.gradient.symm

/-- The second component of the product gradient is the second slice gradient. -/
theorem gradient_snd_eq_slice (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).snd = gradient (fun t => H (WithLp.toLp 2 (z.fst,t))) z.snd := by
  let J : F →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E F)
  have hJ : HasFDerivAt (fun y => WithLp.toLp 2 (z.fst,y)) J z.snd :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp z.snd
      (hasFDerivAt_prodMk_right z.fst z.snd)
  have hg := ((h z).hasGradientAt).comp_hasFDerivAt hJ
  have he : J.adjoint (gradient H z) = (gradient H z).snd := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (gradient H z) (WithLp.toLp 2 (0,u)) = _
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero, zero_add] <;> rfl
  simpa only [he, Function.comp_def] using hg.gradient.symm

/-- The first slice-gradient field inherits the full gradient Lipschitz bound. -/
theorem lipschitzWith_gradient_fst_slice (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ gradient (fun t => H (WithLp.toLp 2 (t,z.snd))) z.fst) := by
  rw [lipschitzWith_iff_norm_sub_le] at hl ⊢
  intro z z'
  rw [← gradient_fst_eq_slice h, ← gradient_fst_eq_slice h]
  exact (WithLp.norm_fst_le E (gradient H z - gradient H z')).trans (hl z z')
/-- The second slice-gradient field inherits the full gradient Lipschitz bound. -/
theorem lipschitzWith_gradient_snd_slice (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ gradient (fun t => H (WithLp.toLp 2 (z.fst,t))) z.snd) := by
  rw [lipschitzWith_iff_norm_sub_le] at hl ⊢
  intro z z'
  rw [← gradient_snd_eq_slice h, ← gradient_snd_eq_slice h]
  exact (WithLp.norm_snd_le E (gradient H z - gradient H z')).trans (hl z z')

end WithLp
