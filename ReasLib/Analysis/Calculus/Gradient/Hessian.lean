/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import ReasLib.Analysis.Calculus.Gradient.CoordinateChange
public import ReasLib.Analysis.Calculus.Gradient.HessianNorm
public import ReasLib.Analysis.InnerProductSpace.Congruence

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Calculus.Gradient.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public section

/-!
# Operator-valued Hessians and uniform bounds

The canonical Hessian is represented as the derivative of the gradient on a real Hilbert space.
Bounds use the Loewner order, so coordinate changes are ordinary operator congruences.
-/

noncomputable section

universe u v

open scoped BigOperators Gradient InnerProduct

/-- The gradient of a `C^{n+1}` real-valued function is `C^n`. -/
theorem ContDiff.gradient_succ {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ∞} {f : E → ℝ}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (gradient f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  unfold gradient
  exact hf.contDiffAt.fderiv_right_succ.continuousLinearMap_comp
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Pointwise, the gradient of a `C^{n+1}` real-valued function is `C^n`. -/
theorem ContDiffAt.gradient_succ {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ∞} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (gradient f) x := by
  unfold gradient
  exact hf.fderiv_right_succ.continuousLinearMap_comp
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The Hessian operator of a twice continuously differentiable real-valued function on an
open set in a real Hilbert space is continuous at each point of that set. -/
theorem ContDiffOn.continuousAt_fderiv_gradient {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hD : IsOpen D) {x : E} (hx : x ∈ D) :
    ContinuousAt (fderiv ℝ (∇ f)) x := by
  have hgrad : ContDiffAt ℝ 1 (∇ f) x := by
    apply ContDiffAt.gradient_succ (n := 1)
    rw [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide]
    exact hf.contDiffAt (hD.mem_nhds hx)
  exact hgrad.continuousAt_fderiv one_ne_zero

/-- The gradient of a real-valued function that is `C²` at a point of a real Hilbert
space is differentiable at that point. -/
theorem ContDiffAt.differentiableAt_gradient_of_two {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (gradient f) x := by
  have hgrad : ContDiffAt ℝ 1 (gradient f) x := by
    apply ContDiffAt.gradient_succ (n := 1)
    rwa [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide]
  exact hgrad.differentiableAt (by norm_num)

/-- The Hessian of a real-valued function, represented as a continuous linear endomorphism. -/
def hessian {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient f) x

/-- The operator-valued Hessian is the derivative of the gradient. -/
theorem hessian_def {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    hessian f x = fderiv ℝ (gradient f) x := by
  rfl

/-- The Riesz image of the Hessian at `x` applied to `u`, evaluated at `v`, is the inner product
of the Hessian applied to `u` with `v`. -/
@[simp] theorem hessian_toDualMap_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x u v : E) :
    (((InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap.comp (hessian f x)) u) v =
      inner ℝ (hessian f x u) v := by
  rfl

/-- If the gradient of `f` is differentiable at `x`, the derivative at `x` of its Riesz image
in the continuous dual is the Hessian followed by the forward Riesz map. -/
theorem hasFDerivAt_toDualMap_gradient {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) (hf : DifferentiableAt ℝ (gradient f) x) :
    HasFDerivAt ((InnerProductSpace.toDualMap ℝ E) ∘ gradient f)
      ((InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap.comp (hessian f x)) x := by
  simpa only [hessian_def, LinearIsometry.coe_toContinuousLinearMap] using
    ((InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt)

/-- Pairing the Hessian with two directions evaluates the second iterated Frechet derivative. -/
theorem hessian_apply_inner {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x u v : E) :
    inner ℝ (hessian f x u) v = iteratedFDeriv ℝ 2 f x ![u, v] := by
  unfold hessian gradient
  have hRiesz :
      fderiv ℝ
          (fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)) x =
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          fderiv ℝ (fderiv ℝ f) x := by
    have hfun :
        (fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)) =
          (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := rfl
    rw [hfun]
    exact LinearIsometryEquiv.comp_fderiv (InnerProductSpace.toDual ℝ E).symm
  rw [hRiesz, ContinuousLinearMap.comp_apply]
  calc
    inner ℝ
        ((InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fderiv ℝ f) x u)) v =
        fderiv ℝ (fderiv ℝ f) x u v := InnerProductSpace.toDual_symm_apply
    _ = iteratedFDeriv ℝ 2 f x ![u, v] := (iteratedFDeriv_two_apply f x ![u, v]).symm

/-- Pairing the Hessian with two directions evaluates the curried second Fréchet derivative. -/
theorem hessian_inner {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x u v : E) :
    inner ℝ (hessian f x u) v = fderiv ℝ (fderiv ℝ f) x u v := by
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
    hessian_apply_inner f x u v

/-- For a real-valued functional `J` on a real Hilbert space, the totalized curried second
Fréchet derivative at `f` in directions `h` and `k` equals the inner product of the Hessian
applied to `h` with `k`. -/
theorem fderiv_fderiv_eq_inner_hessian {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (J : H → ℝ) (f h k : H) :
    fderiv ℝ (fderiv ℝ J) f h k = inner ℝ (hessian J f h) k :=
  (hessian_inner J f h k).symm

/-- The Hessian is the bounded operator representing the bilinear second Fréchet derivative
under the Fréchet–Riesz correspondence. -/
theorem hessian_eq_continuousLinearMapOfBilin {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    hessian f x = InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) := by
  apply ContinuousLinearMap.ext
  intro u
  exact InnerProductSpace.unique_continuousLinearMapOfBilin
    (fderiv ℝ (fderiv ℝ f) x) (hessian_inner f x u)

/-- A symmetric second Fréchet derivative at a point makes the Hessian self-adjoint there. -/
theorem hessian_isSelfAdjoint_of_isSymmSndFDerivAt {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E)
    (hf : IsSymmSndFDerivAt ℝ f x) : IsSelfAdjoint (hessian f x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  calc
    inner ℝ (hessian f x u) v = fderiv ℝ (fderiv ℝ f) x u v := hessian_inner f x u v
    _ = fderiv ℝ (fderiv ℝ f) x v u := hf.eq u v
    _ = inner ℝ (hessian f x v) u := (hessian_inner f x v u).symm
    _ = inner ℝ u (hessian f x v) := real_inner_comm _ _

/-- If `J` is C² at the point with parameter `t` on the affine line from `x` to `y`,
the derivative of the gradient paired with `y - x` along the line is the Hessian quadratic
form in direction `y - x`. -/
lemma hasDerivAt_inner_gradient_lineMap
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {x y : H} {t : ℝ}
    (hJt : ContDiffAt ℝ 2 J (AffineMap.lineMap x y t)) :
    HasDerivAt (fun r : ℝ ↦ inner ℝ (gradient J (AffineMap.lineMap x y r)) (y - x))
      (inner ℝ (hessian J (AffineMap.lineMap x y t) (y - x)) (y - x)) t := by
  have hgrad : ContDiffAt ℝ 1 (gradient J) (AffineMap.lineMap x y t) := by
    apply ContDiffAt.gradient_succ (n := 1)
    rwa [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide]
  have hcomp : HasDerivAt (fun r : ℝ ↦ gradient J (AffineMap.lineMap x y r))
      (hessian J (AffineMap.lineMap x y t) (y - x)) t := by
    rw [hessian_def]
    exact (hgrad.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  simpa using hcomp.inner ℝ (hasDerivAt_const t (y - x))

/-- The Hessian norm agrees with the norm of the second iterated Frechet derivative. -/
theorem norm_hessian_eq_norm_iteratedFDeriv_two {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖hessian f x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  exact norm_fderiv_gradient_eq_norm_iteratedFDeriv_two f x

/-- Twice continuous differentiability makes the Hessian self-adjoint. -/
theorem hessian_isSelfAdjoint {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : IsSelfAdjoint (hessian f x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  calc
    inner ℝ (hessian f x u) v = iteratedFDeriv ℝ 2 f x ![u, v] :=
      hessian_apply_inner f x u v
    _ = iteratedFDeriv ℝ 2 f x ![v, u] := by
      have hSmooth : minSmoothness ℝ 2 ≤ 2 := by simp
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      exact (hf.isSymmSndFDerivAt hSmooth).eq u v
    _ = inner ℝ (hessian f x v) u := (hessian_apply_inner f x v u).symm
    _ = inner ℝ u (hessian f x v) := real_inner_comm _ _

/-- At an interior point of a set on whose interior `f` is `C²`, the Loewner lower
bound by `μ • id` for `μ > 0` is equivalent to the quadratic-form lower bound
`μ * ‖h‖ ^ 2` in every direction `h`. -/
lemma hessian_loewner_lower_bound_iff_quadratic_form_lower_bound
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hμ : 0 < μ) (hf_C2 : ContDiffOn ℝ 2 f (interior Q))
    {x : E} (hx : x ∈ interior Q) :
    μ • (1 : E →L[ℝ] E) ≤ hessian f x ↔
      ∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f x h) h := by
  -- The Loewner order compares the shifted Hessian with zero.
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  constructor
  · intro hshift h
    simpa only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sub_nonneg] using hshift.2 h
  · intro hquad
    have hself : IsSelfAdjoint (hessian f x) :=
      hessian_isSelfAdjoint (hf_C2.contDiffAt (isOpen_interior.mem_nhds hx))
    refine ⟨hself.sub ?_, ?_⟩
    · exact (ContinuousLinearMap.isPositive_one.smul_of_nonneg hμ.le).isSelfAdjoint
    · intro h
      simpa only [sub_apply, smul_apply, one_apply_eq_self,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg] using hquad h

/-- Pointwise lower and upper Loewner bounds on a Hessian. -/
structure HasHessianBoundsAt {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (m M : ℝ) (f : E → ℝ) (x : E) : Prop where
  lower : m • (1 : E →L[ℝ] E) ≤ hessian f x
  upper : hessian f x ≤ M • (1 : E →L[ℝ] E)

/-- Global lower and upper Loewner bounds on a Hessian. -/
def HasHessianBounds {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (m M : ℝ) (f : E → ℝ) : Prop :=
  ∀ x, HasHessianBoundsAt m M f x

/-- A global Hessian bound specializes at every point. -/
theorem HasHessianBounds.at {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m M : ℝ} {f : E → ℝ}
    (h : HasHessianBounds m M f) (x : E) : HasHessianBoundsAt m M f x :=
  h x

/-- Pointwise Hessian bounds at every point assemble into a global Hessian bound. -/
theorem HasHessianBounds.of_forall {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m M : ℝ} {f : E → ℝ}
    (h : ∀ x, HasHessianBoundsAt m M f x) : HasHessianBounds m M f := by
  exact h

/-- Loewner Hessian bounds imply the corresponding quadratic-form inequalities. -/
theorem HasHessianBoundsAt.quadraticForm {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m M : ℝ} {f : E → ℝ} {x : E}
    (h : HasHessianBoundsAt m M f x) (v : E) :
    m * ‖v‖ ^ 2 ≤ inner ℝ (hessian f x v) v ∧
      inner ℝ (hessian f x v) v ≤ M * ‖v‖ ^ 2 := by
  constructor
  · have lower := ContinuousLinearMap.le_def.mp h.lower
    have hv := lower.inner_nonneg_left v
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hv
    linarith
  · have upper := ContinuousLinearMap.le_def.mp h.upper
    have hv := upper.inner_nonneg_left v
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hv
    linarith

/-- A self-adjoint Hessian satisfying quadratic-form inequalities has the corresponding
Loewner bounds. -/
theorem HasHessianBoundsAt.of_quadraticForm {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m M : ℝ} {f : E → ℝ} {x : E}
    (selfAdjoint : IsSelfAdjoint (hessian f x))
    (bounds : ∀ v : E, m * ‖v‖ ^ 2 ≤ inner ℝ (hessian f x v) v ∧
      inner ℝ (hessian f x v) v ≤ M * ‖v‖ ^ 2) :
    HasHessianBoundsAt m M f x := by
  constructor
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    constructor
    · exact selfAdjoint.sub ((IsSelfAdjoint.all m).smul (IsSelfAdjoint.one _))
    · intro v
      have lower := (bounds v).1
      simp only [sub_apply, smul_apply,
        one_apply_eq_self, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      linarith
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    constructor
    · exact ((IsSelfAdjoint.all M).smul (IsSelfAdjoint.one _)).sub selfAdjoint
    · intro v
      have upper := (bounds v).2
      simp only [sub_apply, smul_apply,
        one_apply_eq_self, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      linarith

/-- The Hessian of a finite sum is the sum of the Hessians when every
summand is `C²`. -/
theorem hessian_finset_sum
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : E) :
    hessian (fun y ↦ Finset.sum s fun i => f i y) x =
      Finset.sum s fun i => hessian (f i) x := by
  have hgrad :
      ∇ (fun y ↦ Finset.sum s fun i => f i y) =
        fun y : E ↦ Finset.sum s fun i => ∇ (f i) y := by
    -- Identify the gradient of the finite sum first so the Hessian becomes a derivative of a sum.
    funext y
    exact gradient_sum (u := s) (A := f) (x := y) (fun i hi =>
      (hf i hi).contDiffAt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
  rw [hessian, hgrad]
  calc
    fderiv ℝ (fun y : E ↦ ∑ i ∈ s, ∇ (f i) y) x
        = ∑ i ∈ s, fderiv ℝ (fun y : E ↦ ∇ (f i) y) x := by
            exact fderiv_fun_sum fun i hi =>
              (hf i hi).contDiffAt.differentiableAt_gradient_of_two
    _ = ∑ i ∈ s, hessian (f i) x := by
          simp [hessian]

/-- Precomposing a twice continuously differentiable real scalar field with a continuous linear
map pulls back its Hessian by adjoint congruence. -/
theorem ContinuousLinearMap.comp_right_hessian
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    hessian (f ∘ A) x = A.pullback (hessian f (A x)) := by
  have hgrad : gradient (f ∘ A) = fun z ↦ A.adjoint (gradient f (A z)) := by
    refine gradient_eq fun z ↦ ?_
    have hd : DifferentiableAt ℝ f (A z) :=
      hf.contDiffAt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact hd.hasGradientAt.comp_hasFDerivAt A.hasFDerivAt
  have hinner : HasFDerivAt (fun z ↦ gradient f (A z)) ((hessian f (A x)).comp A) x :=
    (hf.contDiffAt (x := A x)).differentiableAt_gradient_of_two.hasFDerivAt.comp
      x A.hasFDerivAt
  have houter := A.adjoint.hasFDerivAt.comp x hinner
  rw [hessian_def, hgrad]
  simpa only [Function.comp_def, ContinuousLinearMap.pullback_def,
    ContinuousLinearMap.comp_assoc] using
    houter.fderiv

/-- Hessians transform by adjoint congruence under a continuous linear equivalence. -/
theorem ContinuousLinearEquiv.comp_right_hessian
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E ≃L[ℝ] F) (f : F → ℝ) (x : E)
    (hf : DifferentiableAt ℝ (gradient f) (L x)) :
    hessian (f ∘ L) x = L.toContinuousLinearMap.pullback (hessian f (L x)) := by
  have gradient_eq : gradient (f ∘ L) =
      (L.toContinuousLinearMap†) ∘ fun z ↦ gradient f (L z) := by
    funext z
    exact L.comp_right_gradient f z
  rw [hessian, gradient_eq]
  have innerDerivative : HasFDerivAt (fun z ↦ gradient f (L z))
      ((fderiv ℝ (gradient f) (L x)).comp L.toContinuousLinearMap) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  have pullbackDerivative := L.toContinuousLinearMap.adjoint.hasFDerivAt.comp x innerDerivative
  simpa [ContinuousLinearMap.pullback_def, ContinuousLinearMap.comp_assoc, hessian] using
    pullbackDerivative.fderiv

/-- Relative norm bounds on a coordinate map transport pointwise Hessian bounds. -/
theorem HasHessianBoundsAt.comp_continuousLinearEquiv
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m M a b : ℝ} {f : F → ℝ} {x : E} (L : E ≃L[ℝ] F)
    (h : HasHessianBoundsAt m M f (L x))
    (hf : DifferentiableAt ℝ (gradient f) (L x)) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (lowerMap : a • (1 : E →L[ℝ] E) ≤ L.toContinuousLinearMap.pullback 1)
    (upperMap : L.toContinuousLinearMap.pullback 1 ≤ b • (1 : E →L[ℝ] E)) :
    HasHessianBoundsAt (m * a) (M * b) (f ∘ L) x := by
  constructor
  · rw [L.comp_right_hessian f x hf]
    calc
      (m * a) • (1 : E →L[ℝ] E) = m • (a • (1 : E →L[ℝ] E)) := by
        rw [smul_smul]
      _ ≤ m • L.toContinuousLinearMap.pullback 1 :=
        ContinuousLinearMap.smul_mono lowerMap hm
      _ = L.toContinuousLinearMap.pullback (m • (1 : F →L[ℝ] F)) := by
        rw [ContinuousLinearMap.pullback_smul]
      _ ≤ L.toContinuousLinearMap.pullback (hessian f (L x)) :=
        L.toContinuousLinearMap.pullback_mono h.lower
  · rw [L.comp_right_hessian f x hf]
    calc
      L.toContinuousLinearMap.pullback (hessian f (L x)) ≤
          L.toContinuousLinearMap.pullback (M • (1 : F →L[ℝ] F)) :=
        L.toContinuousLinearMap.pullback_mono h.upper
      _ = M • L.toContinuousLinearMap.pullback 1 := by
        rw [ContinuousLinearMap.pullback_smul]
      _ ≤ M • (b • (1 : E →L[ℝ] E)) :=
        ContinuousLinearMap.smul_mono upperMap hM
      _ = (M * b) • (1 : E →L[ℝ] E) := by
        rw [smul_smul]

/-- Relative norm bounds on a coordinate map transport global Hessian bounds. -/
theorem HasHessianBounds.comp_continuousLinearEquiv
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m M a b : ℝ} {f : F → ℝ} (L : E ≃L[ℝ] F)
    (h : HasHessianBounds m M f) (hf : Differentiable ℝ (gradient f))
    (hm : 0 ≤ m) (hM : 0 ≤ M)
    (lowerMap : a • (1 : E →L[ℝ] E) ≤ L.toContinuousLinearMap.pullback 1)
    (upperMap : L.toContinuousLinearMap.pullback 1 ≤ b • (1 : E →L[ℝ] E)) :
    HasHessianBounds (m * a) (M * b) (f ∘ L) := by
  intro x
  exact HasHessianBoundsAt.comp_continuousLinearEquiv L (h (L x)) (hf (L x)) hm hM
    lowerMap upperMap

/-- Hessian bounds are invariant under an isometric linear change of coordinates. -/
theorem HasHessianBounds.comp_linearIsometryEquiv
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m M : ℝ} {f : F → ℝ} (Q : E ≃ₗᵢ[ℝ] F) (h : HasHessianBounds m M f)
    (hf : Differentiable ℝ (gradient f)) (hm : 0 ≤ m) (hM : 0 ≤ M) :
    HasHessianBounds m M (f ∘ Q) := by
  let L : E ≃L[ℝ] F := Q.toContinuousLinearEquiv
  have hgram : L.toContinuousLinearMap.pullback (1 : F →L[ℝ] F) =
      (1 : E →L[ℝ] E) := by
    change Q.toLinearIsometry.toContinuousLinearMap.pullback (1 : F →L[ℝ] F) =
      (1 : E →L[ℝ] E)
    rw [ContinuousLinearMap.pullback_one]
    exact Q.toLinearIsometry.adjoint_comp_self
  have htransport := h.comp_continuousLinearEquiv
    (a := 1) (b := 1) L hf hm hM
    (by rw [one_smul, hgram]) (by rw [one_smul, hgram])
  have hfun : f ∘ L = f ∘ Q := by rfl
  rw [hfun] at htransport
  simpa only [mul_one] using htransport

end

section

open Filter

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hessian map is Fréchet differentiable at a point of `C³` regularity. -/
lemma hessian_hasFDerivAt_of_contDiffAt
    {f : E → ℝ} {x : E} (hcontAt : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (hessian f) (fderiv ℝ (hessian f) x) x := by
  have hgrad_C2 : ContDiffAt ℝ 2 (gradient f) x := by
    apply ContDiffAt.gradient_succ (n := 2)
    rwa [show ((2 : ℕ∞) : WithTop ℕ∞) + 1 = 3 by decide]
  have hhessian_C1 : ContDiffAt ℝ 1 (hessian f) x := by
    rw [show hessian f = fderiv ℝ (gradient f) from funext (hessian_def f)]
    exact hgrad_C2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (hhessian_C1.differentiableAt one_ne_zero).hasFDerivAt

omit [CompleteSpace E] in
/-- The affine line `s ↦ x + s • d` has derivative `d`. -/
private lemma affine_segment_hasDerivAt
    {x d : E} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
  simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add x

/-- For a function that is `C³` at `x`, pairing the Hessian derivative in direction `d` applied
to `w` with `v` evaluates the third Fréchet derivative on `(d, w, v)`. -/
theorem fderiv_hessian_apply_inner
    {f : E → ℝ} {x d w v : E}
    (hcontAt : ContDiffAt ℝ 3 f x) :
    inner ℝ ((fderiv ℝ (hessian f) x d) w) v = iteratedFDeriv ℝ 3 f x ![d, w, v] := by
  let line : ℝ → E := fun s ↦ x + s • d
  let φ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (line s) w)
  let ψ : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 2 f (line s) ![w, v]
  have hEq : ψ =ᶠ[nhds (0 : ℝ)] φ := by
    apply Filter.Eventually.of_forall
    intro s
    exact (hessian_apply_inner f (line s) w v).symm.trans (real_inner_comm _ _)
  have hφ :
      HasDerivAt φ (inner ℝ v ((fderiv ℝ (hessian f) x d) w)) 0 := by
    have hxLine : HasDerivAt line d 0 := by
      simpa [line] using affine_segment_hasDerivAt (x := x) (d := d) 0
    have hhessianDeriv :
        HasFDerivAt (hessian f) (fderiv ℝ (hessian f) (line 0)) (line 0) := by
      simpa [line] using hessian_hasFDerivAt_of_contDiffAt (f := f) (x := x) hcontAt
    have happly :
        HasDerivAt (fun t : ℝ ↦ hessian f (line t) w)
          ((fderiv ℝ (hessian f) (line 0) d) w) 0 := by
      -- Differentiate the Hessian map along the affine line and then evaluate it on `w`.
      have happlyF :
          HasFDerivAt (fun y : E ↦ hessian f y w)
            ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (hessian f) (line 0))) (line 0) := by
        exact (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp (line 0) hhessianDeriv
      exact happlyF.comp_hasDerivAt 0 hxLine
    have hinnerF :
        HasFDerivAt (fun y : E ↦ inner ℝ v y) ((innerSL ℝ) v) (hessian f (line 0) w) := by
      simpa using ((innerSL ℝ) v).hasFDerivAt
    -- The scalar pairing is the composition of the Hessian line with the fixed inner-product
    -- functional against `v`.
    have hzero : line 0 = x := by simp [line]
    have h := hinnerF.comp_hasDerivAt 0 happly
    change HasDerivAt φ (inner ℝ v ((fderiv ℝ (hessian f) (line 0) d) w)) 0 at h
    rwa [hzero] at h
  have hiter2_C1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 f) x := by
    exact hcontAt.iteratedFDeriv_right (m := 1) (i := 2)
      (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)
  have hiter2_deriv :
      HasFDerivAt (iteratedFDeriv ℝ 2 f) (fderiv ℝ (iteratedFDeriv ℝ 2 f) x) x := by
    exact (hiter2_C1.differentiableAt one_ne_zero).hasFDerivAt
  have hψ :
      HasDerivAt ψ (((fderiv ℝ (iteratedFDeriv ℝ 2 f) x) d) ![w, v]) 0 := by
    have hline0 : HasDerivAt line d 0 := by
      simpa [line] using affine_segment_hasDerivAt (x := x) (d := d) 0
    have hcomp :
        HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ 2 f (line t))
          ((fderiv ℝ (iteratedFDeriv ℝ 2 f) x) d) 0 := by
      exact hiter2_deriv.comp_hasDerivAt_of_eq 0 hline0 (by simp [line])
    -- Evaluate the derivative of the bilinear iterated derivative on the ordered pair `(w, v)`.
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![w, v]).hasFDerivAt
      |>.comp_hasDerivAt 0 hcomp
  have hψ_from_φ : HasDerivAt ψ (inner ℝ v ((fderiv ℝ (hessian f) x d) w)) 0 :=
    hφ.congr_of_eventuallyEq hEq
  have hsame :
      inner ℝ v ((fderiv ℝ (hessian f) x d) w) =
        ((fderiv ℝ (iteratedFDeriv ℝ 2 f) x) d) ![w, v] :=
    hψ_from_φ.unique hψ
  rw [real_inner_comm, iteratedFDeriv_succ_apply_left (n := 2)]
  exact hsame

end
