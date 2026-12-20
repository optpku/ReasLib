/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.Convex.UniformConvexity.FirstOrder
import Mathlib.Tactic.Linarith

/-!
# Max representations with uniformly convex dual penalties

A max representation expresses an objective as the supremum of a linear coupling
minus a differentiable, uniformly convex penalty over a closed dual feasible set.
A supplied selector attains this supremum. The power modulus makes the dual
maximand strictly concave and gives uniqueness of the selected maximizer.

In a real Hilbert space, the same modulus strengthens the penalty's first-order
lower bound by a positive multiple of a power of the distance.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 6.
-/

public section

noncomputable section

open scoped Gradient

universe u v

section Normed

variable {E : Type u} {E₂ : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- A max-representation of `f` for the supplied coupling `A`, dual set `Qd`, penalty `g`,
and selector `u`. The set is nonempty and closed, and `g` is differentiable on it and
uniformly convex with modulus `r ↦ (1 / p) * σg * r^p`, where `p ≥ 2` and `σg > 0`.
For each `x`, `u x` maximizes `v ↦ (A x) v - g v` on `Qd` and `f x` equals the
supremum. Uniform convexity implies convexity of `Qd` and uniqueness of the maximizer. -/
class IsMaxRepWithUniformlyConvexDual
    (f : E → ℝ) (A : E →L[ℝ] StrongDual ℝ E₂) (Qd : Set E₂)
    (g : E₂ → ℝ) (u : E → E₂) (p σg : ℝ) : Prop where
  /-- The dual feasible set `Q_d` is nonempty. -/
  dualSet_nonempty : Qd.Nonempty
  /-- The dual feasible set `Q_d` is closed. -/
  dualSet_closed : IsClosed Qd
  /-- The dual term `g` is differentiable on `Q_d`. -/
  dualTerm_differentiableOn : DifferentiableOn ℝ g Qd
  /-- The exponent in the dual uniform-convexity inequality satisfies `p ≥ 2`. -/
  two_le_degree : 2 ≤ p
  /-- The dual uniform-convexity parameter is positive. -/
  dualParameter_pos : 0 < σg
  /-- The dual term is uniformly convex on `Qd` with the normalized degree-`p` power modulus. -/
  dualTerm_uniformConvexOn :
    UniformConvexOn Qd (uniformConvexPowerModulus σg p) g
  /-- The selector gives a feasible maximizer of `v ↦ (A x) v - g v` at each `x`. -/
  argmax_mem (x : E) :
    u x ∈ smoothedPrimalObjectiveArgmax A Qd g 0 0 x
  /-- The represented objective is the supremum of `v ↦ (A x) v - g v` over `Qd`. -/
  objective_eq (x : E) :
    f x = smoothedPrimalObjective A Qd 0 g 0 0 x

namespace IsMaxRepWithUniformlyConvexDual

/-- A max-representation supplies uniform convexity of the dual term together with
feasible argmax membership and the supremum value identity at every primal point. -/
instance instFactDualPayload {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    [h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg] :
    Fact
      (UniformConvexOn Qd (uniformConvexPowerModulus σg p) g ∧
        ∀ x : E,
          u x ∈ smoothedPrimalObjectiveArgmax A Qd g 0 0 x ∧
            f x = smoothedPrimalObjective A Qd 0 g 0 0 x) where
  out := ⟨h.dualTerm_uniformConvexOn, fun x ↦ ⟨h.argmax_mem x, h.objective_eq x⟩⟩

variable {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
  {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}

/-- The feasible set `Qd` is convex by uniform convexity of the dual term on it. -/
theorem dualSet_convex
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) :
    Convex ℝ Qd :=
  h.dualTerm_uniformConvexOn.1

/-- The dual term is strictly convex on `Q_d` because the power modulus is strictly positive on
positive norms once `σ_g > 0` and `p ≥ 2`. -/
theorem dualTerm_strictConvexOn
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) :
    StrictConvexOn ℝ Qd g := by
  refine ⟨h.dualSet_convex, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have huc := h.dualTerm_uniformConvexOn.2 hx hy ha.le hb.le hab
  have hp : 0 < p := by linarith [h.two_le_degree]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm : 0 < ‖x - y‖ := by
    exact norm_pos_iff.mpr hxy'
  have hmod : 0 < uniformConvexPowerModulus σg p ‖x - y‖ := by
    have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
    have hrpow : 0 < Real.rpow ‖x - y‖ p := Real.rpow_pos_of_pos hnorm p
    dsimp [uniformConvexPowerModulus]
    exact mul_pos (mul_pos hp_inv h.dualParameter_pos) hrpow
  exact huc.trans_lt (sub_lt_self _ (mul_pos (mul_pos ha hb) hmod))

/-- For each `x`, the canonical dual maximand `v ↦ (A x) v - g v` is strictly concave on `Q_d`. -/
theorem maximand_strictConcaveOn
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) (x : E) :
    StrictConcaveOn ℝ Qd (smoothedPrimalObjectiveMaximand A g 0 0 x) := by
  have hlinear : ConcaveOn ℝ Qd fun v : E₂ ↦ (A x) v := by
    simpa using (A x).toLinearMap.concaveOn h.dualSet_convex
  have hmaximand :
      smoothedPrimalObjectiveMaximand A g 0 0 x = (fun v : E₂ ↦ (A x) v) - g := by
    funext v
    simp [smoothedPrimalObjectiveMaximand]
  rw [hmaximand]
  exact hlinear.sub_strictConvexOn h.dualTerm_strictConvexOn

/-- The value at the selected feasible maximizer is greatest in the image of the dual maximand
over `Qd`. -/
private theorem argmax_isGreatest
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) (x : E) :
    IsGreatest
      (smoothedPrimalObjectiveMaximand A g 0 0 x '' Qd)
      (smoothedPrimalObjectiveMaximand A g 0 0 x (u x)) := by
  rcases
      (mem_smoothedPrimalObjectiveArgmax_iff A Qd g 0 0 x (u x)).mp
        (h.argmax_mem x) with
    ⟨hu_mem, hu_max⟩
  refine ⟨⟨u x, hu_mem, rfl⟩, ?_⟩
  intro y hy
  rcases hy with ⟨v, hv, rfl⟩
  exact (isMaxOn_iff.mp hu_max) v hv

/-- Strict concavity of the dual maximand makes `u x` its unique feasible maximizer. -/
theorem argmax_eq
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    (x : E) {v : E₂} (hv : v ∈ smoothedPrimalObjectiveArgmax A Qd g 0 0 x) :
    v = u x := by
  rcases
      (mem_smoothedPrimalObjectiveArgmax_iff A Qd g 0 0 x v).mp hv with
    ⟨hv_mem, hv_max⟩
  rcases
      (mem_smoothedPrimalObjectiveArgmax_iff A Qd g 0 0 x (u x)).mp
        (h.argmax_mem x) with
    ⟨hu_mem, hu_max⟩
  exact (h.maximand_strictConcaveOn x).eq_of_isMaxOn hv_max hu_max hv_mem hu_mem

/-- The chosen maximizer realizes the max-representation value
`f x = (A x) (u x) - g (u x)`. -/
theorem objective_eq_argmax
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) (x : E) :
    f x = (A x) (u x) - g (u x) := by
  rw [h.objective_eq x]
  rw [smoothedPrimalObjective_apply]
  rw [(argmax_isGreatest h x).csSup_eq]
  simp [smoothedPrimalObjectiveMaximand]

/-- Every feasible dual point gives a value bounded above by the represented objective. -/
theorem maximand_le_objective
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    (x : E) {v : E₂} (hv : v ∈ Qd) :
    (A x) v - g v ≤ f x := by
  rcases
      (mem_smoothedPrimalObjectiveArgmax_iff A Qd g 0 0 x (u x)).mp
        (h.argmax_mem x) with
    ⟨_, hu_max⟩
  rw [h.objective_eq_argmax x]
  simpa [smoothedPrimalObjectiveMaximand] using (isMaxOn_iff.mp hu_max) v hv

/-- The chosen maximizer is the unique feasible point attaining the max-representation
value of `f x`. -/
theorem argmax_unique
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    (x : E) {v : E₂} (hv : v ∈ Qd)
    (hv_eq : (A x) v - g v = f x) :
    v = u x := by
  apply h.argmax_eq x
  rw [mem_smoothedPrimalObjectiveArgmax_iff]
  refine ⟨hv, ?_⟩
  intro w hw
  simpa [smoothedPrimalObjectiveMaximand, ← hv_eq] using h.maximand_le_objective x hw

end IsMaxRepWithUniformlyConvexDual

end Normed

section Hilbert

variable {E : Type u} {E₂ : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

namespace IsMaxRepWithUniformlyConvexDual

variable {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
  {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}

/-- At a feasible point `u₁` of the real Hilbert space, the within-set gradient of `g` gives
a lower support at every feasible `u₂` with the normalized power remainder in `‖u₂ - u₁‖`. -/
theorem dualTerm_lower_tangent_power
    (h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    {u₁ u₂ : E₂} (hu₁ : u₁ ∈ Qd) (hu₂ : u₂ ∈ Qd) :
    g u₂ ≥ g u₁ + inner ℝ (gradientWithin g Qd u₁) (u₂ - u₁) +
      uniformConvexPowerModulus σg p ‖u₂ - u₁‖ := by
  exact h.dualTerm_uniformConvexOn.lower_tangent_power
    u₁ hu₁ (h.dualTerm_differentiableOn u₁ hu₁) u₂ hu₂

end IsMaxRepWithUniformlyConvexDual

end Hilbert

end
