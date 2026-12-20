/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ReasLib.Analysis.Calculus.Gradient.Comp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-!
# Gradients on Hilbert space products

The two components of the gradient on an ℓ² product are the gradients of
the slices obtained by fixing the other coordinate. Each component field
inherits a Lipschitz bound for the full gradient, and both slice gradients
are jointly continuous for a continuously differentiable function.

On the ordinary product, the Fréchet derivative applied to a pair of
directions is the sum of their inner products with the corresponding slice
gradients. This sum also gives the gradient pairing on the ℓ² product.
-/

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

section

open scoped Gradient

universe v w

variable {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

namespace ReasLib

/-- The Fréchet derivative of a pointwise differentiable real-valued function on a product
of real Hilbert spaces is the sum of the two slice-gradient pairings. -/
theorem fderiv_prod_eq_sum_inner_sliceGradient
    {Φ : E₂ × E₃ → ℝ} {y u : E₂} {z v : E₃}
    (hΦ : DifferentiableAt ℝ Φ (y, z)) :
    fderiv ℝ Φ (y, z) (u, v) =
      inner ℝ (∇ (fun y' : E₂ ↦ Φ (y', z)) y) u +
        inner ℝ (∇ (fun z' : E₃ ↦ Φ (y, z')) z) v := by
  have hleft :
      HasFDerivAt (fun y' : E₂ ↦ Φ (y', z))
        ((fderiv ℝ Φ (y, z)).comp (ContinuousLinearMap.inl ℝ E₂ E₃)) y := by
    exact hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y z)
  have hright :
      HasFDerivAt (fun z' : E₃ ↦ Φ (y, z'))
        ((fderiv ℝ Φ (y, z)).comp (ContinuousLinearMap.inr ℝ E₂ E₃)) z := by
    exact hΦ.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)
  have hsplit : ((u, v) : E₂ × E₃) = (u, (0 : E₃)) + ((0 : E₂), v) := by
    ext <;> simp
  have hleft_apply :
      fderiv ℝ (fun y' : E₂ ↦ Φ (y', z)) y u =
        fderiv ℝ Φ (y, z) (u, (0 : E₃)) := by
    rw [hleft.fderiv]
    simp
  have hright_apply :
      fderiv ℝ (fun z' : E₃ ↦ Φ (y, z')) z v =
        fderiv ℝ Φ (y, z) ((0 : E₂), v) := by
    rw [hright.fderiv]
    simp
  calc
    fderiv ℝ Φ (y, z) (u, v)
        = fderiv ℝ Φ (y, z) (u, (0 : E₃)) + fderiv ℝ Φ (y, z) ((0 : E₂), v) := by
            rw [hsplit, map_add]
    _ = fderiv ℝ (fun y' : E₂ ↦ Φ (y', z)) y u +
          fderiv ℝ (fun z' : E₃ ↦ Φ (y, z')) z v := by
            rw [← hleft_apply, ← hright_apply]
    _ = inner ℝ (∇ (fun y' : E₂ ↦ Φ (y', z)) y) u +
          inner ℝ (∇ (fun z' : E₃ ↦ Φ (y, z')) z) v := by
            rw [← inner_gradient_left (f := fun y' : E₂ ↦ Φ (y', z)) (x := y) (y := u),
              ← inner_gradient_left (f := fun z' : E₃ ↦ Φ (y, z')) (x := z) (y := v)]

end ReasLib

/-- If the lift `w ↦ Φ w.ofLp` is differentiable at `WithLp.toLp 2 (y, z)` in the
canonical `L²` product, its gradient paired with `WithLp.toLp 2 (u, v)` equals the
sum of the two slice gradients paired with `u` and `v`, respectively. -/
theorem sum_partialGradient_pairings_eq_inner_gradient_pair
    {Φ : E₂ × E₃ → ℝ} {y u : E₂} {z v : E₃}
    (hΦ : DifferentiableAt ℝ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z))) :
    inner ℝ (∇ (fun y' : E₂ ↦ Φ (y', z)) y) u +
        inner ℝ (∇ (fun z' : E₃ ↦ Φ (y, z')) z) v =
      inner ℝ
        (∇ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z)))
        (WithLp.toLp 2 (u, v)) := by
  have hΦraw : DifferentiableAt ℝ Φ (y, z) := by
    simpa using
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃).comp_right_differentiableAt_iff).1 hΦ
  have hchain :
      fderiv ℝ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z))
          (WithLp.toLp 2 (u, v)) =
        fderiv ℝ Φ (y, z) (u, v) := by
    have hchain_has :
        HasFDerivAt (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp)
          ((fderiv ℝ Φ (y, z)).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃).toContinuousLinearMap)
          (WithLp.toLp 2 (y, z)) := by
      exact hΦraw.hasFDerivAt.comp (WithLp.toLp 2 (y, z))
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃).hasFDerivAt
    rw [hchain_has.fderiv]
    rfl
  calc
    inner ℝ (∇ (fun y' : E₂ ↦ Φ (y', z)) y) u +
        inner ℝ (∇ (fun z' : E₃ ↦ Φ (y, z')) z) v
      = fderiv ℝ Φ (y, z) (u, v) := by
          symm
          exact ReasLib.fderiv_prod_eq_sum_inner_sliceGradient hΦraw
    _ = fderiv ℝ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z))
          (WithLp.toLp 2 (u, v)) := hchain.symm
    _ = inner ℝ
          (∇ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z)))
          (WithLp.toLp 2 (u, v)) := by
          rw [← inner_gradient_left (f := fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp)
            (x := WithLp.toLp 2 (y, z)) (y := WithLp.toLp 2 (u, v))]

namespace WithLp

/-- The gradient of a real-valued function lifted to the ℓ² product has the two
frozen-coordinate slice gradients as its components at any point where the
original function is differentiable, for any two complete real inner product spaces. -/
theorem gradient_comp_ofLp_toLp (H : E₂ × E₃ → ℝ) (x : E₂) (y : E₃)
    (hH : DifferentiableAt ℝ H (x, y)) :
    gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradient (fun a ↦ H (a, y)) x, gradient (fun b ↦ H (x, b)) y) := by
  -- All three derivatives come from the same derivative of H by the chain rule.
  let derivative := fderiv ℝ H (x, y)
  let forget := (WithLp.prodContinuousLinearEquiv 2 ℝ
    E₂ E₃).toContinuousLinearMap
  have forgetLift (point : E₂ × E₃) :
      forget (WithLp.toLp 2 point) = point := WithLp.ofLp_toLp 2 point
  have jointDeriv : HasFDerivAt (H ∘ WithLp.ofLp) (derivative ∘L forget)
      (WithLp.toLp 2 (x, y)) := by
    have hAt : HasFDerivAt H derivative (forget (WithLp.toLp 2 (x, y))) := by
      rw [forgetLift]
      exact hH.hasFDerivAt
    exact hAt.comp _ forget.hasFDerivAt
  have fstDeriv : HasFDerivAt (fun a ↦ H (a, y))
      (derivative ∘L ContinuousLinearMap.inl ℝ _ _) x :=
    hH.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  have sndDeriv : HasFDerivAt (fun b ↦ H (x, b))
      (derivative ∘L ContinuousLinearMap.inr ℝ _ _) y :=
    hH.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  let jointGradient := gradient (H ∘ WithLp.ofLp) (WithLp.toLp 2 (x, y))
  -- Pairing with a lifted direction reads off the derivative in that direction.
  have jointPairing (point : E₂ × E₃) :
      inner ℝ jointGradient (WithLp.toLp 2 point) = derivative point := by
    simp only [jointGradient, inner_gradient_left, jointDeriv.fderiv,
      ContinuousLinearMap.comp_apply, forgetLift]
  refine WithLp.ofLp_injective 2 ?_
  rw [WithLp.ofLp_toLp]
  refine Prod.ext (ext_inner_right ℝ ?_) (ext_inner_right ℝ ?_)
  · -- Test on the first axis: the second term of the product inner product vanishes.
    intro direction
    calc
      _ = inner ℝ jointGradient (WithLp.toLp 2 (direction, 0)) := by
        simp only [jointGradient, WithLp.prod_inner_apply, inner_zero_right, add_zero]
      _ = derivative (direction, 0) := jointPairing _
      _ = _ := by
        rw [inner_gradient_left, fstDeriv.fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply]
  · -- Test on the second axis in the same way to recover the other slice gradient.
    intro direction
    calc
      _ = inner ℝ jointGradient (WithLp.toLp 2 (0, direction)) := by
        simp only [jointGradient, WithLp.prod_inner_apply, inner_zero_right, zero_add]
      _ = derivative (0, direction) := jointPairing _
      _ = _ := by
        rw [inner_gradient_left, sndDeriv.fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply]

/-- Both partial gradients of a `C¹` coupling are jointly continuous. -/
theorem continuous_slice_gradients {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {H : E × F → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (fun p : E × F ↦
      gradient (fun x ↦ H (x, p.2)) p.1) ∧
    Continuous (fun p : E × F ↦
      gradient (fun y ↦ H (p.1, y)) p.2) := by
  -- Identify the pair of slice gradients with the joint gradient in ℓ² coordinates.
  let forget := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have hLift : ContDiff ℝ 1 (H ∘ forget) :=
    hH.comp_continuousLinearMap (g := forget.toContinuousLinearMap)
  have hGrad : Continuous (gradient (H ∘ forget)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hLift.continuous_fderiv one_ne_zero)
  have hPair : Continuous (fun p : E × F ↦
      (gradient (fun x ↦ H (x, p.2)) p.1, gradient (fun y ↦ H (p.1, y)) p.2)) := by
    have hEq : forget ∘ gradient (H ∘ forget) ∘ WithLp.toLp 2 = fun p ↦
        (gradient (fun x ↦ H (x, p.2)) p.1, gradient (fun y ↦ H (p.1, y)) p.2) := by
      funext p
      have hGradPair := WithLp.gradient_comp_ofLp_toLp H p.1 p.2 (hH.differentiable one_ne_zero p)
      exact (congrArg (WithLp.ofLp) hGradPair).trans (WithLp.ofLp_toLp _ _)
    rw [← hEq]
    exact forget.continuous.comp (hGrad.comp (WithLp.prod_continuous_toLp 2 _ _))
  exact ⟨hPair.fst, hPair.snd⟩

end WithLp

end
