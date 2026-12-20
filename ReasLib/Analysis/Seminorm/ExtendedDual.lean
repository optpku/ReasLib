/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Seminorm.DualNorm

/-!
# Extended-real duals and support of seminorm balls

The extended dual of a real seminorm is the support function of its closed
unit ball. It may be infinite when the pairing is unbounded. In finite
dimension, a separated seminorm has finite extended dual values, equal
to the real dual norm after coercion to `EReal`.

For a centered ball of nonnegative radius, the support value scales by the
radius. If a set lies between two such balls, their radii times the dual
norm give lower and upper bounds for its real support value. The same
bounds apply in directions obtained from a linear map.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

@[expose] public section

noncomputable section

namespace Seminorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extended-real dual of a seminorm is the support function of its closed unit ball.
It can take the value `⊤` when the seminorm is degenerate. -/
def extendedDual (q : Seminorm ℝ E) : E → EReal :=
  SupportFunction.support_function_primal {u | q u ≤ 1}

/-- A bound on the pairings with every vector of the closed unit ball bounds the extended dual
at the same direction. -/
theorem extendedDual_le_of_unit_ball_pairing_bound
    (q : Seminorm ℝ E) {g : E} {C : ℝ}
    (hC : ∀ u : E, q u ≤ 1 → inner ℝ g u ≤ C) :
    q.extendedDual g ≤ (C : EReal) := by
  rw [extendedDual, SupportFunction.support_function_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨u, hu, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hC u hu)

/-- In finite dimension, the extended dual of a separated seminorm agrees with the real
dual norm coerced to `EReal`. Both values are attained on the closed primal unit ball. -/
theorem extendedDual_eq_dualNorm [FiniteDimensional ℝ E]
    (q : Seminorm ℝ E) [q.IsNorm] (g : E) :
    q.extendedDual g = (q.dualNorm g : EReal) := by
  obtain ⟨u, hu, huEq, huMax⟩ := q.dualNorm_attained_on_closedBall g
  have hgreatest :
      IsGreatest ((fun v : E ↦ inner ℝ g v) '' q.closedBall 0 1) (inner ℝ g u) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact huMax hv
  have hgreatestEReal :
      IsGreatest ((fun v : E ↦ (inner ℝ g v : EReal)) '' q.closedBall 0 1)
        (inner ℝ g u : EReal) := by
    simpa only [Set.image_image] using (EReal.coe_strictMono.map_isGreatest).2 hgreatest
  rw [extendedDual, SupportFunction.support_function_eq_sSup, ← q.closedBall_zero_eq,
    hgreatestEReal.csSup_eq, huEq]

end Seminorm

namespace SupportFunction

open scoped Pointwise

universe u v

section

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The primal support value of the centered closed unit ball of a separated seminorm
in a finite-dimensional real inner-product space is its dual norm coerced to `EReal`. -/
theorem support_function_primal_unitBall_eq_dualNorm
    (p : Seminorm ℝ F) [p.IsNorm] (u : F) :
    support_function_primal (p.closedBall 0 1) u = (p.dualNorm u : EReal) := by
  simpa only [Seminorm.extendedDual, p.closedBall_zero_eq] using p.extendedDual_eq_dualNorm u

/-- The real primal support value of the centered closed unit ball of a separated seminorm
in a finite-dimensional real inner-product space equals its dual norm. -/
theorem support_function_primal_unitBall_toReal_eq_dualNorm
    (p : Seminorm ℝ F) [p.IsNorm] (u : F) :
    (support_function_primal (p.closedBall 0 1) u).toReal = p.dualNorm u := by
  rw [support_function_primal_unitBall_eq_dualNorm, EReal.toReal_coe]

/-- In a finite-dimensional real inner-product space, the primal support value of a centered
closed ball of a separated seminorm at nonnegative radius `γ` is the coercion of `γ`
times the dual norm of the direction. -/
-- Proof sketch: rewrite the radius-`γ` ball as a dilation of the unit ball, move that dilation to
-- the support-function argument, and then invoke positive homogeneity and the unit-ball formula.
lemma support_function_primal_closedBall_eq_mul_dualNorm
    (p : Seminorm ℝ F) [Seminorm.IsNorm p] {γ : ℝ} (hγ : 0 ≤ γ) (u : F) :
    support_function_primal (p.closedBall 0 γ) u = ((γ * p.dualNorm u : ℝ) : EReal) := by
  have hunit_nonempty : (p.closedBall 0 1 : Set F).Nonempty := by
    exact ⟨0, by simp⟩
  calc
    support_function_primal (p.closedBall 0 γ) u = support_function_primal (γ • p.closedBall 0 1) u := by
      rw [Seminorm.closedBall_zero_eq_smul_unitBall p hγ]
    _ = support_function_primal (p.closedBall 0 1) (γ • u) :=
      (congrFun (support_function_primal_comp_smul (p.closedBall 0 1) γ) u).symm
    _ = (γ : EReal) * support_function_primal (p.closedBall 0 1) u := by
      exact support_function_primal_nonneg_smul
        (p.closedBall 0 1) hunit_nonempty u γ hγ
    _ = (γ : EReal) * ((p.dualNorm u : ℝ) : EReal) := by
      rw [support_function_primal_unitBall_eq_dualNorm p u]
    _ = ((γ * p.dualNorm u : ℝ) : EReal) := by
      rw [← EReal.coe_mul]

/-- If a set lies between centered closed balls of a separated seminorm on a finite-dimensional
real inner-product space, its real primal support value is bounded by the two radii times the
dual norm of the direction. Nonnegativity of the inner radius and the two inclusions imply
nonnegativity of the outer radius by testing membership of zero. -/
theorem primal_toReal_dualNorm_bounds
    (Q2 : Set F) (p : Seminorm ℝ F) [Seminorm.IsNorm p]
    (γ₀ γ₁ : ℝ) (hγ₀_nonneg : 0 ≤ γ₀)
    (hQ2_lower : p.closedBall 0 γ₀ ⊆ Q2)
    (hQ2_upper : Q2 ⊆ p.closedBall 0 γ₁)
    (u : F) :
    γ₀ * p.dualNorm u ≤ (support_function_primal Q2 u).toReal ∧
      (support_function_primal Q2 u).toReal ≤ γ₁ * p.dualNorm u := by
  -- First prove the support-function sandwich in `EReal`, then convert both
  -- sides to real inequalities only after finiteness is established.
  have hzero_mem_lower : (0 : F) ∈ p.closedBall 0 γ₀ := by
    simpa [Seminorm.mem_closedBall_zero] using hγ₀_nonneg
  have hzero_mem_Q2 : (0 : F) ∈ Q2 := hQ2_lower hzero_mem_lower
  have hzero_mem_upper : (0 : F) ∈ p.closedBall 0 γ₁ := hQ2_upper hzero_mem_Q2
  have hγ₁_nonneg : 0 ≤ γ₁ := by
    simpa [Seminorm.mem_closedBall_zero] using hzero_mem_upper
  have hlower_ereal :
      ((γ₀ * p.dualNorm u : ℝ) : EReal) ≤ support_function_primal Q2 u := by
    have hsubset : support_function_primal (p.closedBall 0 γ₀) u ≤ support_function_primal Q2 u :=
      support_function_primal_mono hQ2_lower u
    rw [support_function_primal_closedBall_eq_mul_dualNorm p hγ₀_nonneg u] at hsubset
    exact hsubset
  have hupper_ereal :
      support_function_primal Q2 u ≤ ((γ₁ * p.dualNorm u : ℝ) : EReal) := by
    calc
      support_function_primal Q2 u ≤ support_function_primal (p.closedBall 0 γ₁) u :=
        support_function_primal_mono hQ2_upper u
      _ = ((γ₁ * p.dualNorm u : ℝ) : EReal) := by
        rw [support_function_primal_closedBall_eq_mul_dualNorm p hγ₁_nonneg u]
  have hsupport_ne_bot : support_function_primal Q2 u ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (γ₀ * p.dualNorm u)).trans_le hlower_ereal)
  have hsupport_ne_top : support_function_primal Q2 u ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper_ereal
  constructor
  · -- The lower `EReal` comparison becomes the lower real inequality once the support value is
    -- known to be finite from above.
    have hlower_real :
        ((γ₀ * p.dualNorm u : ℝ) : EReal).toReal ≤ (support_function_primal Q2 u).toReal := by
      exact EReal.toReal_le_toReal hlower_ereal (EReal.coe_ne_bot _) hsupport_ne_top
    simpa only [EReal.toReal_coe] using hlower_real
  · -- The lower bound rules out `⊥` for the support value.
    have hupper_real :
        (support_function_primal Q2 u).toReal ≤ ((γ₁ * p.dualNorm u : ℝ) : EReal).toReal := by
      exact EReal.toReal_le_toReal hupper_ereal hsupport_ne_bot (EReal.coe_ne_top _)
    simpa only [EReal.toReal_coe] using hupper_real

end

/-- If a set in a finite-dimensional real inner-product space lies between centered closed balls
of a separated seminorm with nonnegative inner radius, its real primal support value at `A x`
is bounded by the two radii times the dual norm of `A x`. The outer radius is nonnegative by
the two inclusions. -/
theorem primal_toReal_comp_dualNorm_bounds
    {X : Type v} [AddCommGroup X] [Module ℝ X]
    {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : X →ₗ[ℝ] F) (Q2 : Set F) (p : Seminorm ℝ F) [Seminorm.IsNorm p]
    (γ₀ γ₁ : ℝ) (hγ₀_nonneg : 0 ≤ γ₀)
    (hQ2_lower : p.closedBall 0 γ₀ ⊆ Q2)
    (hQ2_upper : Q2 ⊆ p.closedBall 0 γ₁)
    (x : X) :
    γ₀ * p.dualNorm (A x) ≤ (support_function_primal Q2 (A x)).toReal ∧
      (support_function_primal Q2 (A x)).toReal ≤ γ₁ * p.dualNorm (A x) :=
  primal_toReal_dualNorm_bounds Q2 p γ₀ γ₁ hγ₀_nonneg hQ2_lower hQ2_upper (A x)

end SupportFunction
