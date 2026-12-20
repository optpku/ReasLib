/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import ReasLib.Analysis.Convex.PartialInfimum

/-!
# Local-model decrease on a closed ball

At a center `x`, the decrease is the objective value `f x` minus the
infimum of the local model over the closed ball about `x`. The definition
uses the extended-real partial infimum and restricts to centers where it
is finite. A lower bound on the model over the ball suffices for finiteness
and gives the corresponding formula with the real infimum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 4.
-/

@[expose] public section

noncomputable section

universe u

variable {E₁ : Type u} [PseudoMetricSpace E₁]

private def localModelClosedBallRelation (r : NNReal) : Set (E₁ × E₁) :=
  {z | z.2 ∈ Metric.closedBall z.1 r}

/-- The centers where the extended-real infimum of `ψ x` on the radius-`r` closed ball
about `x` is finite. -/
abbrev localModelFiniteDomain (ψ : E₁ → E₁ → ℝ) (r : NNReal) : Set E₁ :=
  {x | partialInfProjection {z | z.2 ∈ Metric.closedBall z.1 r}
      (Real.toEReal ∘ Function.uncurry ψ) x ≠ ⊤ ∧
    partialInfProjection {z | z.2 ∈ Metric.closedBall z.1 r}
      (Real.toEReal ∘ Function.uncurry ψ) x ≠ ⊥}

private theorem uncurry_image_localModelClosedBallFiber_eq
    (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁) :
    Function.uncurry ψ '' {z : E₁ × E₁ | z ∈ localModelClosedBallRelation r ∧ z.1 = x} =
      ψ x '' Metric.closedBall x r := by
  ext t
  constructor
  · rintro ⟨⟨x', y⟩, hz, rfl⟩
    rcases hz with ⟨hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(x, y), ⟨hy, rfl⟩, rfl⟩

/-- If `ψ x` is bounded below on the radius-`r` closed ball about `x`, its infimum
there is finite, since the ball contains its center. -/
theorem mem_localModelFiniteDomain_of_bddBelow
    (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁)
    (hψ : BddBelow (ψ x '' Metric.closedBall x r)) :
    x ∈ localModelFiniteDomain ψ r := by
  change partialInfProjection (localModelClosedBallRelation r)
      (Real.toEReal ∘ Function.uncurry ψ) x ≠ ⊤ ∧
    partialInfProjection (localModelClosedBallRelation r)
      (Real.toEReal ∘ Function.uncurry ψ) x ≠ ⊥
  rw [partialInfProjection_eq_sInf]
  constructor
  · have hupper :
        sInf ((Real.toEReal ∘ Function.uncurry ψ) ''
          {z : E₁ × E₁ | z ∈ localModelClosedBallRelation r ∧ z.1 = x}) ≤
          (ψ x x : EReal) :=
      sInf_le ⟨(x, x), ⟨Metric.mem_closedBall_self r.2, rfl⟩, rfl⟩
    exact (hupper.trans_lt (EReal.coe_lt_top _)).ne
  · obtain ⟨a, ha⟩ := hψ
    have hlower : (a : EReal) ≤
        sInf ((Real.toEReal ∘ Function.uncurry ψ) ''
          {z : E₁ × E₁ | z ∈ localModelClosedBallRelation r ∧ z.1 = x}) := by
      apply le_sInf
      rintro _ ⟨⟨x', y⟩, ⟨hy, hcenter⟩, rfl⟩
      change x' = x at hcenter
      subst x'
      exact EReal.coe_le_coe_iff.mpr (ha ⟨y, hy, rfl⟩)
    exact ((EReal.bot_lt_coe _).trans_le hlower).ne'

private theorem partialInfProjection_closedBall_eq_coe_sInf
    (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁)
    (hψ : BddBelow (ψ x '' Metric.closedBall x r)) :
    partialInfProjection (localModelClosedBallRelation r)
        (Real.toEReal ∘ Function.uncurry ψ) x =
      (sInf (ψ x '' Metric.closedBall x r) : ℝ) := by
  have hx := mem_localModelFiniteDomain_of_bddBelow ψ r x hψ
  have hreal := extendedRealRealPart_partialInfProjection_eq_sInf
    (Q := localModelClosedBallRelation r) (φ := Function.uncurry ψ) (x := x) hx
  rw [uncurry_image_localModelClosedBallFiber_eq] at hreal
  rw [← hreal]
  exact (coe_extendedRealRealPart
    (f := partialInfProjection (localModelClosedBallRelation r)
      (Real.toEReal ∘ Function.uncurry ψ)) (x := x) hx).symm

/-- A pointwise nonnegative local model has a closed-ball image that is bounded below by `0`. -/
theorem bddBelow_image_closedBall_of_nonneg
    (ψ : E₁ → E₁ → ℝ) (r : NNReal)
    (hψ : ∀ x y, 0 ≤ ψ x y) (x : E₁) :
    BddBelow (ψ x '' Metric.closedBall x r) := by
  refine ⟨0, ?_⟩
  rintro z ⟨y, -, rfl⟩
  exact hψ x y

/-- The objective value `f x` minus the real part of the infimum of `ψ x` on the radius-`r`
closed ball about `x`, defined for centers where that infimum is finite. -/
def localModelDecrease
    (f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal) :
    localModelFiniteDomain ψ r → ℝ :=
  fun x ↦
    f x - extendedRealRealPart
      (partialInfProjection
        {z | z.2 ∈ Metric.closedBall z.1 r}
        (Real.toEReal ∘ Function.uncurry ψ)) x

/-- Pointwise evaluation of the finite-domain local-model decrease after supplying a finiteness
proof for the canonical closed-ball partial infimum. -/
abbrev localModelDecreaseAt
    (f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal)
    (x : E₁) (hx : x ∈ localModelFiniteDomain ψ r) : ℝ :=
  localModelDecrease f ψ r ⟨x, hx⟩

/-- At a center `x` with finite local-model infimum, the decrease is `f x` minus the
real infimum of `ψ x` on the radius-`r` closed ball about `x`. -/
theorem localModelDecreaseAt_eq_sub_sInf
    (f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal)
    (x : E₁) (hx : x ∈ localModelFiniteDomain ψ r) :
    localModelDecreaseAt f ψ r x hx = f x - sInf (ψ x '' Metric.closedBall x r) := by
  change f x - extendedRealRealPart
      (partialInfProjection
        (localModelClosedBallRelation r)
        (Real.toEReal ∘ Function.uncurry ψ)) x =
    f x - sInf (ψ x '' Metric.closedBall x r)
  congr 1
  calc
    extendedRealRealPart
        (partialInfProjection
          (localModelClosedBallRelation r)
          (Real.toEReal ∘ Function.uncurry ψ)) x =
      sInf (Function.uncurry ψ ''
        {z : E₁ × E₁ | z ∈ localModelClosedBallRelation r ∧ z.1 = x}) := by
          exact extendedRealRealPart_partialInfProjection_eq_sInf
            (Q := localModelClosedBallRelation r) (φ := Function.uncurry ψ) (x := x) hx
    _ = sInf (ψ x '' Metric.closedBall x r) := by
      rw [uncurry_image_localModelClosedBallFiber_eq]

/-- If `ψ x` is bounded below on the radius-`r` closed ball about `x`, evaluating the
decrease with the resulting finiteness proof gives `f x` minus the real infimum on that ball. -/
theorem localModelDecreaseAt_eq_sub_sInf_of_bddBelow
    (f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁)
    (hψ : BddBelow (ψ x '' Metric.closedBall x r)) :
    localModelDecreaseAt f ψ r x (mem_localModelFiniteDomain_of_bddBelow ψ r x hψ) =
      f x - sInf (ψ x '' Metric.closedBall x r) := by
  simpa using localModelDecreaseAt_eq_sub_sInf f ψ r x
    (mem_localModelFiniteDomain_of_bddBelow ψ r x hψ)

end
