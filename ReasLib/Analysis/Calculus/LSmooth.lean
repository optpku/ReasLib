/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Group.Uniform

public import ReasLib.Analysis.Normed.Affine
public import ReasLib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.GCongr

/-!
# Functions with Lipschitz Fréchet derivative

A real-valued function is `L`-smooth on a set if it is differentiable
at every point of the set and its Fréchet derivative is `L)-Lipschitz
there. Global smoothness with some finite constant defines `C^{1,1}`.
On the real line the bound can be expressed using scalar derivatives,
and on a real Hilbert space it can be expressed using gradients.

The module gives smoothness bounds for nonnegative weighted sums and
for composition with continuous affine maps. In the affine composition
bound the smoothness constant is multiplied by the squared operator
norm of the linear part.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function is `L`-smooth on `D` when it is differentiable at every
point of `D` and its Fréchet derivative is `L`-Lipschitz on `D`. -/
def is_l_smooth_on (f : E → ℝ) (D : Set E) (L : NNReal) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (fderiv ℝ f) D

/-- A real-valued function is `C^{1,1}` when it is differentiable everywhere and its
Fréchet derivative is globally Lipschitz with some nonnegative constant `L`. -/
def is_c11 (f : E → ℝ) : Prop :=
  ∃ L : NNReal, is_l_smooth_on f Set.univ L

/-- An `L`-smooth function on `D` is equivalently differentiable at every point of `D` and
satisfies the operator-norm estimate `‖f'(x) - f'(y)‖ ≤ L ‖x - y‖` for all `x, y ∈ D`. -/
theorem is_l_smooth_on_iff {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  rw [is_l_smooth_on, lipschitzOnWith_iff_norm_sub_le]

/-- For a globally Lf-smooth objective, the derivative norm at xBar is at most the derivative
norm at y plus Lf times the distance between y and xBar. -/
theorem is_l_smooth_on.fderiv_norm_le_add
    {f : E → ℝ} {Lf : NNReal} (hf : is_l_smooth_on f Set.univ Lf)
    {xBar y : E} :
    ‖fderiv ℝ f xBar‖ ≤
      (Lf : ℝ) * ‖y - xBar‖ + ‖fderiv ℝ f y‖ := by
  have hLip := (is_l_smooth_on_iff.mp hf).2 xBar (by simp) y (by simp)
  rw [norm_sub_rev y xBar]
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hLip)

/-- Every affine functional on a real normed space is globally `0`-smooth. -/
theorem is_l_smooth_affine_functional (b : E →L[ℝ] ℝ) (c : ℝ) :
    is_l_smooth_on (fun x ↦ b x + c) Set.univ 0 := by
  rw [is_l_smooth_on_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    exact b.differentiableAt.add_const c
  · intro x hx y hy
    simp

/-- Precomposition with a real linear isometry preserves global `L`-smoothness. -/
theorem is_l_smooth_on.comp_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗᵢ[ℝ] F) (f : F → ℝ) (L : NNReal)
    (hf : is_l_smooth_on f Set.univ L) :
    is_l_smooth_on (fun x ↦ f (A x)) Set.univ L := by
  rw [is_l_smooth_on_iff] at hf ⊢
  have hderiv (x : E) :
      fderiv ℝ (fun z ↦ f (A z)) x =
        (fderiv ℝ f (A x)).comp A.toContinuousLinearMap :=
    ((hf.1 (A x) (Set.mem_univ _)).hasFDerivAt.comp x
      A.toContinuousLinearMap.hasFDerivAt).fderiv
  refine ⟨fun x _ ↦ (hf.1 (A x) (Set.mem_univ _)).comp x
    A.toContinuousLinearMap.differentiableAt, ?_⟩
  intro x _ y _
  rw [hderiv x, hderiv y]
  have hsub :
      (fderiv ℝ f (A x)).comp A.toContinuousLinearMap -
          (fderiv ℝ f (A y)).comp A.toContinuousLinearMap =
        (fderiv ℝ f (A x) - fderiv ℝ f (A y)).comp A.toContinuousLinearMap := by
    ext z
    rfl
  rw [hsub]
  calc
    ‖(fderiv ℝ f (A x) - fderiv ℝ f (A y)).comp A.toContinuousLinearMap‖
        ≤ ‖fderiv ℝ f (A x) - fderiv ℝ f (A y)‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
          intro z
          simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            A.norm_map] using (fderiv ℝ f (A x) - fderiv ℝ f (A y)).le_opNorm (A z)
    _ ≤ (L : ℝ) * ‖A x - A y‖ :=
      hf.2 (A x) (Set.mem_univ _) (A y) (Set.mem_univ _)
    _ = (L : ℝ) * ‖x - y‖ := by rw [← map_sub, A.norm_map]

/-- A nonnegative weighted sum of globally smooth functions is globally smooth, with
smoothness constant given by the same weighted sum. -/
theorem is_l_smooth_on.nonneg_weighted_sum
    {f1 f2 : E → ℝ} {L1 L2 gamma1 gamma2 : NNReal}
    (hs1 : is_l_smooth_on f1 Set.univ L1)
    (hs2 : is_l_smooth_on f2 Set.univ L2) :
    is_l_smooth_on
      (fun x ↦ (gamma1 : ℝ) * f1 x + (gamma2 : ℝ) * f2 x)
      Set.univ
      (gamma1 * L1 + gamma2 * L2) := by
  -- Rewrite smoothness into differentiability plus the derivative-Lipschitz estimate.
  rw [is_l_smooth_on_iff] at hs1 hs2 ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    -- Each weighted summand is differentiable, hence so is their sum.
    simpa [smul_eq_mul] using!
      ((hs1.1 x hx).const_smul (gamma1 : ℝ)).add ((hs2.1 x hx).const_smul (gamma2 : ℝ))
  · intro x hx y hy
    have hxderiv :
        fderiv ℝ (fun z ↦ (gamma1 : ℝ) * f1 z + (gamma2 : ℝ) * f2 z) x =
          (gamma1 : ℝ) • fderiv ℝ f1 x + (gamma2 : ℝ) • fderiv ℝ f2 x := by
      -- Compute the derivative of the weighted sum using the sum rule and constant-scalar rule.
      have hsmul :
          fderiv ℝ (((gamma1 : ℝ) • f1) + ((gamma2 : ℝ) • f2)) x =
            (gamma1 : ℝ) • fderiv ℝ f1 x + (gamma2 : ℝ) • fderiv ℝ f2 x := by
        rw [fderiv_add
          ((hs1.1 x hx).const_smul (gamma1 : ℝ))
          ((hs2.1 x hx).const_smul (gamma2 : ℝ))]
        simp [fderiv_const_smul_field]
      simpa [Pi.smul_apply, smul_eq_mul] using! hsmul
    have hyderiv :
        fderiv ℝ (fun z ↦ (gamma1 : ℝ) * f1 z + (gamma2 : ℝ) * f2 z) y =
          (gamma1 : ℝ) • fderiv ℝ f1 y + (gamma2 : ℝ) • fderiv ℝ f2 y := by
      -- The same derivative formula holds at the second point.
      have hsmul :
          fderiv ℝ (((gamma1 : ℝ) • f1) + ((gamma2 : ℝ) • f2)) y =
            (gamma1 : ℝ) • fderiv ℝ f1 y + (gamma2 : ℝ) • fderiv ℝ f2 y := by
        rw [fderiv_add
          ((hs1.1 y hy).const_smul (gamma1 : ℝ))
          ((hs2.1 y hy).const_smul (gamma2 : ℝ))]
        simp [fderiv_const_smul_field]
      simpa [Pi.smul_apply, smul_eq_mul] using! hsmul
    have hsub :
        (gamma1 : ℝ) • fderiv ℝ f1 x + (gamma2 : ℝ) • fderiv ℝ f2 x -
            ((gamma1 : ℝ) • fderiv ℝ f1 y + (gamma2 : ℝ) • fderiv ℝ f2 y) =
          (gamma1 : ℝ) • (fderiv ℝ f1 x - fderiv ℝ f1 y) +
            (gamma2 : ℝ) • (fderiv ℝ f2 x - fderiv ℝ f2 y) := by
      -- Reassociate the subtraction so the triangle inequality applies termwise.
      ext z
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    calc
      ‖fderiv ℝ (fun z ↦ (gamma1 : ℝ) * f1 z + (gamma2 : ℝ) * f2 z) x -
          fderiv ℝ (fun z ↦ (gamma1 : ℝ) * f1 z + (gamma2 : ℝ) * f2 z) y‖
          =
          ‖(gamma1 : ℝ) • (fderiv ℝ f1 x - fderiv ℝ f1 y) +
              (gamma2 : ℝ) • (fderiv ℝ f2 x - fderiv ℝ f2 y)‖ := by
            rw [hxderiv, hyderiv, hsub]
      _ ≤ ‖(gamma1 : ℝ) • (fderiv ℝ f1 x - fderiv ℝ f1 y)‖ +
            ‖(gamma2 : ℝ) • (fderiv ℝ f2 x - fderiv ℝ f2 y)‖ := norm_add_le _ _
      _ = (gamma1 : ℝ) * ‖fderiv ℝ f1 x - fderiv ℝ f1 y‖ +
            (gamma2 : ℝ) * ‖fderiv ℝ f2 x - fderiv ℝ f2 y‖ := by
            simp [norm_smul]
      _ ≤ (gamma1 : ℝ) * ((L1 : ℝ) * ‖x - y‖) +
            (gamma2 : ℝ) * ((L2 : ℝ) * ‖x - y‖) := by
            gcongr
            · exact hs1.2 x hx y hy
            · exact hs2.2 x hx y hy
      _ = ((gamma1 * L1 + gamma2 * L2 : NNReal) : ℝ) * ‖x - y‖ := by
            simp [add_mul, mul_assoc, mul_left_comm, mul_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Precomposing a globally smooth function with a continuous affine map multiplies its
smoothness constant by the square of the operator norm of the linear part. -/
theorem is_l_smooth_on.precompose_continuousAffineMap
    {f : V → ℝ} {φ : E →ᴬ[ℝ] V} {L : NNReal}
    (hs : is_l_smooth_on f Set.univ L) :
    is_l_smooth_on
      (fun x ↦ f (φ x))
      Set.univ
      (L * ‖φ.contLinear‖₊ ^ (2 : ℕ)) := by
  -- Rewrite smoothness into differentiability plus a derivative-Lipschitz estimate.
  rw [is_l_smooth_on_iff] at hs ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    -- Differentiability is preserved under composition with the affine map.
    exact ((hs.1 (φ x) (by simp)).hasFDerivAt.comp x φ.hasFDerivAt).differentiableAt
  · intro x hx y hy
    have hxderiv :
        fderiv ℝ (fun z ↦ f (φ z)) x =
          (fderiv ℝ f (φ x)).comp φ.contLinear :=
      φ.fderiv_comp (x := x) (hs.1 (φ x) (by simp))
    have hyderiv :
        fderiv ℝ (fun z ↦ f (φ z)) y =
          (fderiv ℝ f (φ y)).comp φ.contLinear :=
      φ.fderiv_comp (x := y) (hs.1 (φ y) (by simp))
    have hsub :
        (fderiv ℝ f (φ x)).comp φ.contLinear -
            (fderiv ℝ f (φ y)).comp φ.contLinear =
          (fderiv ℝ f (φ x) - fderiv ℝ f (φ y)).comp φ.contLinear := by
      -- Move the subtraction inside the left factor before applying the operator-norm estimate.
      ext z
      rfl
    calc
      ‖fderiv ℝ (fun z ↦ f (φ z)) x - fderiv ℝ (fun z ↦ f (φ z)) y‖
          =
          ‖(fderiv ℝ f (φ x) - fderiv ℝ f (φ y)).comp φ.contLinear‖ := by
            rw [hxderiv, hyderiv, hsub]
      _ ≤ ‖fderiv ℝ f (φ x) - fderiv ℝ f (φ y)‖ * ‖φ.contLinear‖ := by
            exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L : ℝ) * ‖φ x - φ y‖ * ‖φ.contLinear‖ := by
            gcongr
            exact hs.2 (φ x) (by simp) (φ y) (by simp)
      _ ≤ (L : ℝ) * (‖φ.contLinear‖ * ‖x - y‖) * ‖φ.contLinear‖ := by
            gcongr
            exact φ.norm_sub_le x y
      _ = ((L * ‖φ.contLinear‖₊ ^ (2 : ℕ)) : ℝ) * ‖x - y‖ := by
            simp [pow_two, mul_left_comm, mul_comm]

end

namespace ReasLib.Analysis.Calculus

/-- On the real line, smoothness is equivalent to Lipschitz control of the ordinary derivative. -/
theorem lipschitzWith_deriv_of_is_l_smooth_on_real
    {f : ℝ → ℝ} {L : NNReal}
    (hs : is_l_smooth_on f Set.univ L) :
    LipschitzWith L (deriv f) := by
  rw [is_l_smooth_on_iff] at hs
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hderiv := hs.2 x (by simp) y (by simp)
  have hfderiv_sub :
      fderiv ℝ f x - fderiv ℝ f y =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv f x - deriv f y) := by
    ext z
    simp [sub_eq_add_neg, smul_sub]
  have hspan :
      ‖ContinuousLinearMap.toSpanSingleton ℝ (deriv f x - deriv f y)‖ ≤
        (L : ℝ) * ‖x - y‖ := by
    simpa [hfderiv_sub] using hderiv
  simpa using hspan

/-- A differentiable real function with Lipschitz derivative is smooth on the whole line. -/
theorem is_l_smooth_on_of_lipschitzWith_deriv_real
    {f : ℝ → ℝ} {L : NNReal}
    (hdiff : Differentiable ℝ f)
    (hlip : LipschitzWith L (deriv f)) :
    is_l_smooth_on f Set.univ L := by
  rw [is_l_smooth_on_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hdiff x
  · intro x hx y hy
    have hscalar : ‖deriv f x - deriv f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa using hlip.norm_sub_le x y
    have hfderiv_sub :
        fderiv ℝ f x - fderiv ℝ f y =
          ContinuousLinearMap.toSpanSingleton ℝ (deriv f x - deriv f y) := by
      ext z
      simp [sub_eq_add_neg, smul_sub]
    have hspan :
        ‖ContinuousLinearMap.toSpanSingleton ℝ (deriv f x - deriv f y)‖ ≤
          (L : ℝ) * ‖x - y‖ := by
      simpa using hscalar
    simpa [hfderiv_sub] using hspan

end ReasLib.Analysis.Calculus

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a real Hilbert space, `is_l_smooth_on` is equivalently differentiability on `D` together
with `L`-Lipschitz control of the canonical gradient field on `D`. -/
theorem is_l_smooth_on_iff_lipschitzOnWith_gradient {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (∇ f) D := by
  rw [is_l_smooth_on]
  constructor
  · rintro ⟨hdiff, hderiv⟩
    refine ⟨hdiff, ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le] at hderiv ⊢
    intro x hx y hy
    have hx' := hdiff x hx
    have hy' := hdiff y hy
    have hxy : ‖InnerProductSpace.toDual ℝ E (∇ f x - ∇ f y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [hx'.hasGradientAt.hasFDerivAt.fderiv, hy'.hasGradientAt.hasFDerivAt.fderiv, map_sub]
        using hderiv hx hy
    rwa [(InnerProductSpace.toDual ℝ E).norm_map] at hxy
  · rintro ⟨hdiff, hgrad⟩
    refine ⟨hdiff, ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le] at hgrad ⊢
    intro x hx y hy
    have hx' := hdiff x hx
    have hy' := hdiff y hy
    have hxy : ‖InnerProductSpace.toDual ℝ E (∇ f x - ∇ f y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
      rw [(InnerProductSpace.toDual ℝ E).norm_map]
      exact hgrad hx hy
    simpa only [hx'.hasGradientAt.hasFDerivAt.fderiv, hy'.hasGradientAt.hasFDerivAt.fderiv, map_sub]
      using hxy

/-- In a real Hilbert space, `is_l_smooth_on` is equivalently differentiability on `D` together
with the norm difference estimate for the gradient field. -/
theorem is_l_smooth_on_iff_forall_norm_sub_le {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D,
          ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  rw [is_l_smooth_on_iff_lipschitzOnWith_gradient, lipschitzOnWith_iff_norm_sub_le]

end

/-- Enlarging a smoothness constant preserves the derivative Lipschitz bound. -/
theorem is_l_smooth_on.mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {L₁ L₂ : NNReal}
    (hh : is_l_smooth_on h Set.univ L₁) (hL : L₁ ≤ L₂) :
    is_l_smooth_on h Set.univ L₂ := by
  rw [is_l_smooth_on_iff] at hh ⊢
  refine ⟨hh.1, ?_⟩
  intro x hx y hy
  exact le_trans (hh.2 x hx y hy) (by gcongr)

-- Proof sketch: differentiability is preserved by scalar multiplication and constant shifts, and
-- the derivative differences scale by the absolute value of the scalar factor.
/-- Multiplying a smooth function by a nonnegative scalar scales its smoothness constant by that scalar; subtracting a constant does not change it. -/
theorem is_l_smooth_on.const_mul_sub_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c d : ℝ) (hc : 0 ≤ c) {h : E → ℝ} {L : NNReal}
    (hh : is_l_smooth_on h Set.univ L) :
    is_l_smooth_on
      (fun x : E ↦ c * h x - d)
      Set.univ
      (Real.toNNReal c * L) := by
  rw [is_l_smooth_on_iff] at hh ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    -- Constant shifts do not affect differentiability, and scalar multiplication preserves it.
    exact ((hh.1 x hx).const_mul c).sub_const d
  · intro x hx y hy
    -- The derivative of `x ↦ c * h x - d` is just `c` times the derivative of `h`.
    have hxmul : DifferentiableAt ℝ (fun z : E ↦ c • h z) x := (hh.1 x hx).const_smul c
    have hymul : DifferentiableAt ℝ (fun z : E ↦ c • h z) y := (hh.1 y hy).const_smul c
    have hfun : (fun z : E ↦ c * h z - d) = (fun z : E ↦ c • h z) - fun _ : E ↦ d := by
      ext z
      simp [smul_eq_mul]
    have hxderiv :
        fderiv ℝ (fun z : E ↦ c * h z - d) x = c • fderiv ℝ h x := by
      calc
        fderiv ℝ (fun z : E ↦ c * h z - d) x
            = fderiv ℝ ((fun z : E ↦ c • h z) - fun _ : E ↦ d) x := by
                rw [hfun]
        _ = fderiv ℝ (fun z : E ↦ c • h z) x - fderiv ℝ (fun _ : E ↦ d) x := by
              rw [fderiv_sub hxmul (differentiableAt_const d)]
        _ = c • fderiv ℝ h x := by
              simpa using! congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := h) c) x
    have hyderiv :
        fderiv ℝ (fun z : E ↦ c * h z - d) y = c • fderiv ℝ h y := by
      calc
        fderiv ℝ (fun z : E ↦ c * h z - d) y
            = fderiv ℝ ((fun z : E ↦ c • h z) - fun _ : E ↦ d) y := by
                rw [hfun]
        _ = fderiv ℝ (fun z : E ↦ c • h z) y - fderiv ℝ (fun _ : E ↦ d) y := by
              rw [fderiv_sub hymul (differentiableAt_const d)]
        _ = c • fderiv ℝ h y := by
              simpa using! congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := h) c) y
    calc
      ‖fderiv ℝ (fun z : E ↦ c * h z - d) x - fderiv ℝ (fun z : E ↦ c * h z - d) y‖
          = ‖c • (fderiv ℝ h x - fderiv ℝ h y)‖ := by
              rw [hxderiv, hyderiv, smul_sub]
      _ = |c| * ‖fderiv ℝ h x - fderiv ℝ h y‖ := norm_smul _ _
      _ = c * ‖fderiv ℝ h x - fderiv ℝ h y‖ := by
            rw [abs_of_nonneg hc]
      _ ≤ c * ((L : ℝ) * ‖x - y‖) := by
            gcongr
            exact hh.2 x hx y hy
      _ = (((Real.toNNReal c) * L : NNReal) : ℝ) * ‖x - y‖ := by
            have hcoeff : c * (L : ℝ) = (((Real.toNNReal c) * L : NNReal) : ℝ) := by
              simpa [Real.toNNReal_of_nonneg hc]
            calc
              c * ((L : ℝ) * ‖x - y‖) = (c * (L : ℝ)) * ‖x - y‖ := by ring
              _ = (((Real.toNNReal c) * L : NNReal) : ℝ) * ‖x - y‖ := by rw [hcoeff]
