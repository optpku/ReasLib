/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.EReal
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Optimization.Proximal.WithTop
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.WithTop
import ReasLib.Optimization.Proximal.WithTop.Optimality

/-!
# Proximal-gradient steps for functions with infinite values

A forward–backward step first subtracts the gradient of the smooth
perturbation scaled by the reciprocal of the quadratic penalty parameter,
then applies the set-valued proximal mapping. Completing the square
identifies this set with the minimizers of the penalty plus the linearized
perturbation and the quadratic term. For a step from `u` to `v` with inverse
stepsize `t > 0` and an `L`-Lipschitz gradient, the module constructs a
Fréchet subgradient of the sum at `v` of norm at most `(t + L) ‖v - u‖`.
-/

public section

namespace Moreau

/-- The proximal forward–backward step for `f` and `h` returns the set of proximal
candidates for `f` at the center obtained by subtracting `penalty⁻¹ • gradient h point`
from `point`. For a positive quadratic penalty parameter, the forward step size is
`penalty⁻¹`. -/
@[expose] noncomputable def prox_gradient_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → WithTop ℝ) (h : E → ℝ) (penalty : ℝ) (point : E) : Set E :=
  Moreau.prox f penalty (point - penalty⁻¹ • gradient h point)

/-- The proximal forward–backward candidate set is the Moreau proximal set of `f`
at the center shifted by the gradient of `h` scaled by the reciprocal penalty. -/
theorem prox_gradient_step_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → WithTop ℝ) (h : E → ℝ) (penalty : ℝ) (point : E) :
    prox_gradient_step f h penalty point =
      Moreau.prox f penalty (point - penalty⁻¹ • gradient h point) := by
  rfl

/-- The scaled squared norm of `v + t⁻¹ • g`
splits into a linear term, a quadratic term in `v`, and a term independent of `v`. -/
private lemma scaledNormSqAddInvSmul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v g : E) {t : ℝ} (ht : t ≠ 0) :
    (t / 2) * ‖v + t⁻¹ • g‖ ^ 2 =
      (inner ℝ v g + (t / 2) * ‖v‖ ^ 2) + (t / 2) * ‖t⁻¹ • g‖ ^ 2 := by
  -- Expand the square and cancel the reciprocal in the cross term.
  rw [norm_add_sq_real, real_inner_smul_right]
  field_simp [ht]
  ring

/-- At the shifted center `x - t⁻¹ • g`,
the Moreau objective is the linearized objective plus a finite term independent of `z`. -/
private lemma objectiveSubInvSmul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : E → WithTop ℝ) (x g z : E) {t : ℝ} (ht : t ≠ 0) :
    Moreau.objective σ (t / 2) (x - t⁻¹ • g) z =
      (σ z + WithTop.some (inner ℝ (z - x) g + (t / 2) * ‖z - x‖ ^ 2)) +
        WithTop.some ((t / 2) * ‖t⁻¹ • g‖ ^ 2) := by
  -- Express the displacement in terms of `z - x` before expanding the penalty.
  have hshift : z - (x - t⁻¹ • g) = (z - x) + t⁻¹ • g := by
    abel
  rw [objective_apply, hshift, scaledNormSqAddInvSmul _ _ ht]
  rw [WithTop.coe_add, add_assoc]

/-- Adding a real constant to a `WithTop ℝ`-valued
objective preserves and reflects minimality. -/
private lemma isMinOnAddFiniteConst_iff {α : Type*} (f : α → WithTop ℝ)
    (s : Set α) (y : α) (c : ℝ) :
    IsMinOn (fun z ↦ f z + ↑c) s y ↔ IsMinOn f s y := by
  -- Cancel the finite shift in each comparison, including at infinite values of `f`.
  simp only [isMinOn_iff, WithTop.add_le_add_iff_right WithTop.coe_ne_top]

/-- For a nonzero parameter `t`, a proximal point at the shifted center `x - t⁻¹ • g`
globally minimizes `σ` plus the linear term given by `g` and the quadratic penalty at `x`. -/
theorem mem_prox_sub_inv_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : E → WithTop ℝ) (x y g : E) (t : ℝ) (ht : t ≠ 0) :
    y ∈ Moreau.prox σ t (x - t⁻¹ • g) ↔
      IsMinOn (fun z ↦ σ z + WithTop.some
        (inner ℝ (z - x) g + (t / 2) * ‖z - x‖ ^ 2)) Set.univ y := by
  -- The two objectives differ by a finite constant, which cancels in the minimum criterion.
  let f : E → WithTop ℝ := fun z ↦
    σ z + WithTop.some (inner ℝ (z - x) g + (t / 2) * ‖z - x‖ ^ 2)
  let c : ℝ := (t / 2) * ‖t⁻¹ • g‖ ^ 2
  have hobj : Moreau.objective σ (t / 2) (x - t⁻¹ • g) = fun z ↦ f z + ↑c :=
    funext fun z ↦ objectiveSubInvSmul σ x g z ht
  rw [mem_prox_iff, hobj, isMinOnAddFiniteConst_iff]

/-- For a continuously differentiable `h`, a proper lower semicontinuous `σ`, and `0 < t`,
a proximal forward-backward step from `x` is exactly a global minimizer of `σ` plus the
linearization of `h` at `x` and the quadratic penalty. -/
theorem mem_prox_gradient_step_iff {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hSmooth : ContDiff ℝ 1 h)
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ) (ht : 0 < t) :
    y ∈ Moreau.prox σ t (x - t⁻¹ • gradient h x) ↔
      IsMinOn (fun z ↦ σ z + WithTop.some
        (inner ℝ (z - x) (gradient h x) + (t / 2) * ‖z - x‖ ^ 2)) Set.univ y := by
  exact mem_prox_sub_inv_smul_iff σ x y (gradient h x) t (ne_of_gt ht)

/-- For continuously differentiable `h`, proper lower semicontinuous `σ`, and `0 < t`,
a global minimizer of `σ` plus the linearization of `h` at `x` and the quadratic penalty
belongs to the Moreau proximal set at the gradient step from `x`. -/
theorem mem_prox_gradient_step {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hSmooth : ContDiff ℝ 1 h)
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ) (ht : 0 < t)
    (hMin : IsMinOn (fun z ↦ σ z + WithTop.some
      (inner ℝ (z - x) (gradient h x) + (t / 2) * ‖z - x‖ ^ 2)) Set.univ y) :
    y ∈ Moreau.prox σ t (x - t⁻¹ • gradient h x) := by
  exact (mem_prox_gradient_step_iff h σ x y t hSmooth hProper hLsc ht).mpr hMin

open Subdifferential
open scoped RealInnerProductSpace

/-- For a proper penalty `f` and a real perturbation `h` differentiable at the
successor `v` with `L`-Lipschitz gradient, a proximal-gradient step from `u` with
inverse stepsize `t > 0` gives a Fréchet subgradient of the lifted sum at `v`.
The residual norm is at most `(t + L) * ‖v - u‖`. -/
theorem prox_gradient_frechet_residual {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [InnerProductSpace ℝ E] {f : E → WithTop ℝ} {h : E → ℝ} {L : NNReal}
    {u v : E} {t : ℝ} (ht : 0 < t) (hf : WithTop.IsProper f)
    (hh : DifferentiableAt ℝ h v) (hLip : LipschitzWith L (gradient h))
    (hv : v ∈ Moreau.prox f t (u - t⁻¹ • gradient h u)) :
    let r := t • (u - v) - gradient h u + gradient h v
    r ∈ frechet (fun w ↦ WithBot.some (f w + ↑(h w))) v ∧
      ‖r‖ ≤ (t + (L : ℝ)) * ‖v - u‖ := by
  -- Identify the proximal support slope and add the successor gradient.
  obtain ⟨hFinite, hSupport⟩ := Moreau.quadratic_support_of_mem_prox hf hv
  rw [sub_right_comm u (t⁻¹ • gradient h u) v, smul_sub, smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul] at hSupport
  dsimp only
  refine ⟨?_, ?_⟩
  · apply (mem_frechet_add_real_iff hh.hasGradientAt).mpr
    rw [add_sub_cancel_right]
    refine mem_frechet_withTop_iff.mpr ⟨hFinite, ?_⟩
    intro ε hε
    -- The quadratic error is little-o of the displacement norm.
    have hSquared := Asymptotics.isLittleO_pow_sub_sub v (m := 2) (by decide)
    filter_upwards [(hSquared.const_mul_left (t / 2)).bound hε] with w hw
    have hquad : (t / 2) * ‖w - v‖ ^ 2 ≤ ε * ‖w - v‖ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (div_nonneg ht.le zero_le_two) (sq_nonneg _))] using hw
    exact (add_le_add_right (WithTop.coe_le_coe.mpr (sub_le_sub_left hquad _)) _).trans
      (hSupport w)
  · -- The two gradient terms contribute at most `L * ‖v - u‖`.
    have hLipStep := hLip.dist_le_mul v u
    rw [dist_eq_norm, dist_eq_norm] at hLipStep
    rw [sub_add_eq_add_sub, add_sub_assoc, add_mul]
    calc
      _ ≤ ‖t • (u - v)‖ + ‖gradient h v - gradient h u‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le, norm_sub_rev u v]
        exact add_le_add_right hLipStep _

end Moreau
