/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Seminorm.DualBall
public import ReasLib.Analysis.Convex.Subdifferential.WithTopRiesz

/-!
# Asphericity at the origin

Asphericity bounds the set of continuous linear slopes supporting a real-valued function
at zero between dual closed balls with radii `0 < γ₀ ≤ γ₁`. For the ambient norm
seminorm these are operator-norm balls. In a complete real inner-product space the Riesz
identification gives the equivalent containment of the vector subdifferential at zero
between ordinary closed balls.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 7.
-/

@[expose] public section

open Metric
open scoped WithTopConvexAnalysis

universe u

section

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scalars `γ₀ ≤ γ₁` satisfy the asphericity condition for `f` with respect to
the seminorm `p` when the dual affine supports of `f` at the origin are sandwiched between
the corresponding dual closed balls of radii `γ₀` and `γ₁`. -/
def SatisfiesAsphericityCondition (f : E → ℝ) (p : Seminorm ℝ E) (γ₀ γ₁ : ℝ) : Prop :=
  0 < γ₀ ∧
    γ₀ ≤ γ₁ ∧
    dualClosedBall p γ₀ ⊆ {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} ∧
    {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} ⊆ dualClosedBall p γ₁

/-- For the ambient norm seminorm, the asphericity condition is equivalent to the same
sandwich of dual affine supports at the origin by operator-norm closed balls. -/
theorem satisfiesAsphericityCondition_normSeminorm_iff
    (f : E → ℝ) (γ₀ γ₁ : ℝ) :
    SatisfiesAsphericityCondition f (normSeminorm ℝ E) γ₀ γ₁ ↔
      0 < γ₀ ∧
        γ₀ ≤ γ₁ ∧
        closedBall (0 : StrongDual ℝ E) γ₀ ⊆
          {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} ∧
        {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} ⊆
          closedBall (0 : StrongDual ℝ E) γ₁ := by
  constructor
  · rintro ⟨hγ₀, hγ₀γ₁, hlower, hupper⟩
    refine ⟨hγ₀, hγ₀γ₁, ?_, ?_⟩
    · simpa [dualClosedBall_normSeminorm_eq_closedBall, hγ₀.le] using hlower
    · have hγ₁ : 0 ≤ γ₁ := le_trans hγ₀.le hγ₀γ₁
      simpa [dualClosedBall_normSeminorm_eq_closedBall, hγ₁] using hupper
  · rintro ⟨hγ₀, hγ₀γ₁, hlower, hupper⟩
    refine ⟨hγ₀, hγ₀γ₁, ?_, ?_⟩
    · simpa [dualClosedBall_normSeminorm_eq_closedBall, hγ₀.le] using hlower
    · have hγ₁ : 0 ≤ γ₁ := le_trans hγ₀.le hγ₀γ₁
      simpa [dualClosedBall_normSeminorm_eq_closedBall, hγ₁] using hupper

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a complete real inner-product space, asphericity for the ambient norm seminorm is
equivalent to the vector subdifferential of the pointwise lift of `f` to `WithTop ℝ` at zero
lying between the closed balls of radii `0 < γ₀ ≤ γ₁`. -/
theorem satisfiesAsphericityCondition_normSeminorm_iff_subdifferential
    (f : E → ℝ) (γ₀ γ₁ : ℝ) :
    SatisfiesAsphericityCondition f (normSeminorm ℝ E) γ₀ γ₁ ↔
      0 < γ₀ ∧
        γ₀ ≤ γ₁ ∧
        closedBall (0 : E) γ₀ ⊆ ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ∧
        ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ⊆ closedBall (0 : E) γ₁ := by
  rw [satisfiesAsphericityCondition_normSeminorm_iff]
  have ball_iff (r : ℝ) (x : E) :
      (InnerProductSpace.toDual ℝ E) x ∈ closedBall (0 : StrongDual ℝ E) r ↔
        x ∈ closedBall (0 : E) r := by
    simp only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  have support_iff (g : StrongDual ℝ E) :
      (InnerProductSpace.toDual ℝ E).symm g ∈ ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ↔
        g ∈ {g : StrongDual ℝ E | ∀ y : E, f 0 + g y ≤ f y} :=
    toDual_symm_mem_subdifferential_zero_iff
  constructor
  · rintro ⟨hγ₀, hγ₀γ₁, hlower, hupper⟩
    refine ⟨hγ₀, hγ₀γ₁, ?_, ?_⟩
    · intro x hx
      have hxSub := (support_iff ((InnerProductSpace.toDual ℝ E) x)).mpr
        (hlower ((ball_iff γ₀ x).mpr hx))
      rwa [LinearIsometryEquiv.symm_apply_apply] at hxSub
    · intro x hx
      apply (ball_iff γ₁ x).mp
      apply hupper
      apply (support_iff ((InnerProductSpace.toDual ℝ E) x)).mp
      rwa [LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨hγ₀, hγ₀γ₁, hlower, hupper⟩
    refine ⟨hγ₀, hγ₀γ₁, ?_, ?_⟩
    · intro g hg
      apply (support_iff g).mp
      apply hlower
      apply (ball_iff γ₀ ((InnerProductSpace.toDual ℝ E).symm g)).mp
      rwa [LinearIsometryEquiv.apply_symm_apply]
    · intro g hg
      have hgBall := (ball_iff γ₁ ((InnerProductSpace.toDual ℝ E).symm g)).mpr
        (hupper ((support_iff g).mpr hg))
      rwa [LinearIsometryEquiv.apply_symm_apply] at hgBall
