/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
public import ReasLib.Analysis.Convex.StrongConvex.Sublevel
public import ReasLib.Analysis.Seminorm.Separated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimizers of strongly convex objectives

A real-valued objective with positive strong-convexity modulus has at most
one minimizer on its feasible set. In finite dimensions, lower
semicontinuity on a nonempty closed feasible set gives attainment by
minimizing on a compact sublevel set. The module also gives versions for
continuous objectives in proper spaces and for strong convexity relative
to a separated seminorm, which yields a positive ambient-norm modulus.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

public section

noncomputable section

universe u

namespace StrongConvexOn

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive strongly convex real-valued objective on a feasible set has at most one feasible
minimizer. -/
theorem eq_of_isMinOn
    {Q : Set E} {μ : ℝ} {f : E → ℝ} (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    {xStar₁ xStar₂ : E}
    (hxStar₁ : xStar₁ ∈ Q) (hmin₁ : IsMinOn f Q xStar₁)
    (hxStar₂ : xStar₂ ∈ Q) (hmin₂ : IsMinOn f Q xStar₂) :
    xStar₁ = xStar₂ := by
  -- Positive strong convexity implies strict convexity on the feasible set.
  have hstrict : StrictConvexOn ℝ Q f := hf.strictConvexOn hμ
  -- Strict convexity identifies any two feasible minimizers.
  exact hstrict.eq_of_isMinOn hmin₁ hmin₂ hxStar₁ hxStar₂

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, a positive strongly convex real-valued objective on
a nonempty closed feasible set has a unique feasible minimizer once the objective is lower
semicontinuous on that feasible set. -/
theorem existsUnique_isMinOn_of_isClosed_lowerSemicontinuousOn
    {Q : Set E} {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hf_lower : LowerSemicontinuousOn f Q)
    (hQ_nonempty : Q.Nonempty) (hQ_closed : IsClosed Q) :
    ∃! x : E, x ∈ Q ∧ IsMinOn f Q x := by
  rcases hQ_nonempty with ⟨x0, hx0Q⟩
  let S : Set E := constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) (f x0)
  have hx0S : x0 ∈ S := by
    -- The chosen feasible base point belongs to its own constrained sublevel slice.
    exact mem_constrainedSublevelSet_iff.2 ⟨hx0Q, le_rfl⟩
  have hS_subset : S ⊆ Q := by
    -- Membership in the constrained sublevel slice includes feasibility.
    intro x hx
    exact (mem_constrainedSublevelSet_iff.mp hx).1
  have hS_eq_preimage :
      S = Q ∩ f ⁻¹' Set.Iic (f x0) := by
    -- Identify the constrained sublevel set as an intersection with a preimage.
    ext x
    constructor
    · intro hx
      rcases mem_constrainedSublevelSet_iff.mp hx with ⟨hxQ, hxfx⟩
      refine ⟨hxQ, ?_⟩
      simpa using hxfx
    · rintro ⟨hxQ, hxfx⟩
      refine mem_constrainedSublevelSet_iff.2 ⟨hxQ, ?_⟩
      simpa using hxfx
  have hS_closed : IsClosed S := by
    -- Lower semicontinuity on `Q` makes the base slice closed after rewriting it as
    -- `Q ∩ f ⁻¹' Set.Iic (f x0)`.
    obtain ⟨v, hv_closed, hv_eq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic.mp hf_lower) (f x0)
    rw [hS_eq_preimage, hv_eq]
    exact hQ_closed.inter hv_closed
  have hS_bounded : Bornology.IsBounded S := by
    simpa [S] using hf.isBounded_constrainedSublevelSet (α := f x0) hμ
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  have hf_lower_S : LowerSemicontinuousOn f S :=
    hf_lower.mono hS_subset
  obtain ⟨xStar, hxStarS, hxStarMinS⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨x0, hx0S⟩ hS_compact hf_lower_S
  have hxStarQ : xStar ∈ Q := hS_subset hxStarS
  have hxStarMinQ : IsMinOn f Q xStar := by
    -- The compact-slice minimizer is already minimal on `S`; outside `S` every feasible point
    -- has objective value strictly above the threshold `f x0`.
    intro y hyQ
    by_cases hyS : y ∈ S
    · exact hxStarMinS hyS
    · have hy_gt : f x0 < f y := by
        refine lt_of_not_ge ?_
        intro hy_le
        have hy_mem : y ∈ S := by
          refine mem_constrainedSublevelSet_iff.2 ⟨hyQ, ?_⟩
          show (((↑) : ℝ → WithTop ℝ) ∘ f) y ≤ (f x0 : WithTop ℝ)
          simpa using hy_le
        exact hyS hy_mem
      have hxStar_le_x0 : f xStar ≤ f x0 := hxStarMinS hx0S
      exact le_trans hxStar_le_x0 hy_gt.le
  refine ⟨xStar, ⟨hxStarQ, hxStarMinQ⟩, ?_⟩
  intro y hy
  -- Positive strong convexity upgrades existence to uniqueness of the feasible minimizer.
  exact hf.eq_of_isMinOn hμ hy.1 hy.2 hxStarQ hxStarMinQ

end FiniteDimensional

/-- In a proper real normed space, a positive strongly convex real-valued objective
that is continuous on a nonempty closed feasible set has a unique feasible minimizer. -/
theorem existsUnique_isMinOn_of_isClosed [ProperSpace E]
    {Q : Set E} {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hf_cont : ContinuousOn f Q)
    (hQ_nonempty : Q.Nonempty) (hQ_closed : IsClosed Q) :
    ∃! x : E, x ∈ Q ∧ IsMinOn f Q x := by
  have hFinite : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one (isCompact_closedBall (0 : E) 1)
  exact @existsUnique_isMinOn_of_isClosed_lowerSemicontinuousOn E _ _ hFinite Q f μ
    hf hμ hf_cont.lowerSemicontinuousOn hQ_nonempty hQ_closed

/-- In a proper real normed space, a real-valued objective that is continuous and strongly
convex with positive modulus on a nonempty closed feasible set attains its minimum there. -/
theorem exists_isMinOn_of_isClosed [ProperSpace E]
    {Q : Set E} {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hf_cont : ContinuousOn f Q)
    (hQ_nonempty : Q.Nonempty) (hQ_closed : IsClosed Q) :
    ∃ x : E, x ∈ Q ∧ IsMinOn f Q x :=
  (hf.existsUnique_isMinOn_of_isClosed hμ hf_cont hQ_nonempty hQ_closed).exists

end StrongConvexOn

section FiniteDimensional

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {Q : Set E} {f : E → ℝ}

/-- On a finite-dimensional real normed space, strong convexity with respect to a separated
seminorm produces ordinary ambient-norm strong convexity for some positive modulus. -/
-- Proof sketch: a genuine norm `p` on a finite-dimensional real normed space dominates the
-- ambient norm up to a positive constant. Insert that comparison into the defining
-- `StrongConvexOnWith p μ Q f` inequality to
-- obtain `StrongConvexOnWith (normSeminorm ℝ E) ν Q f` for some `ν > 0`, then rewrite with
-- `strongConvexOnWith_normSeminorm_iff`.
theorem StrongConvexOnWith.exists_pos_strongConvexOn
    (hf : StrongConvexOnWith p μ Q f) :
    ∃ ν > 0, StrongConvexOn Q ν f := by
  obtain ⟨C, hC_pos, hnorm_le⟩ := p.exists_norm_le_mul
  let ν : ℝ := μ / C ^ (2 : ℕ)
  have hμ_nonneg : 0 ≤ μ := le_of_lt hf.2.1
  have hν_pos : 0 < ν := by
    dsimp [ν]
    have hC2_pos : 0 < C ^ (2 : ℕ) := by
      positivity
    exact div_pos hf.2.1 hC2_pos
  have hnorm_version : StrongConvexOnWith (normSeminorm ℝ E) ν Q f := by
    refine ⟨hf.1, hν_pos, ?_⟩
    intro x hx y hy a b ha hb hab
    have hbase := hf.2.2 hx hy ha hb hab
    have hsq :
        ‖x - y‖ ^ (2 : ℕ) ≤ C ^ (2 : ℕ) * (p (x - y)) ^ (2 : ℕ) := by
      have hxy := hnorm_le (x - y)
      have hright_nonneg : 0 ≤ C * p (x - y) := by
        exact mul_nonneg hC_pos.le (apply_nonneg p (x - y))
      have hsq_mul :
          ‖x - y‖ * ‖x - y‖ ≤ (C * p (x - y)) * (C * p (x - y)) := by
        exact mul_le_mul hxy hxy (norm_nonneg _) hright_nonneg
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq_mul
    have hcorr :
        (ν / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (μ / 2) * (p (x - y)) ^ (2 : ℕ) := by
      have hfactor_nonneg : 0 ≤ ν / 2 := by
        positivity
      have hmul :
          (ν / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
            (ν / 2) * (C ^ (2 : ℕ) * (p (x - y)) ^ (2 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hsq hfactor_nonneg
      have hC2_ne : C ^ (2 : ℕ) ≠ 0 := by
        positivity
      calc
        (ν / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
            (ν / 2) * (C ^ (2 : ℕ) * (p (x - y)) ^ (2 : ℕ)) := hmul
        _ = (μ / 2) * (p (x - y)) ^ (2 : ℕ) := by
          dsimp [ν]
          field_simp [hC2_ne]
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    have hscaled :
        a * b * ((ν / 2) * ‖x - y‖ ^ (2 : ℕ)) ≤
          a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hcorr hab_nonneg
    have hsub :
        a • f x + b • f y - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) ≤
          a • f x + b • f y - a * b * ((ν / 2) * ‖x - y‖ ^ (2 : ℕ)) := by
      exact sub_le_sub_left hscaled (a • f x + b • f y)
    exact hbase.trans hsub
  refine ⟨ν, hν_pos, ?_⟩
  exact (strongConvexOnWith_normSeminorm_iff.mp hnorm_version).2

/-- On a nonempty closed feasible set in a finite-dimensional real
normed space, a function that is continuous on the feasible set and strongly convex with
respect to a separated seminorm has a unique feasible minimizer. -/
-- Proof sketch: pass to an ambient-norm strong-convexity modulus, bound the basepoint sublevel
-- set, then combine compact attainment with strict-convex uniqueness.
theorem StrongConvexOnWith.existsUnique_isMinOn_of_isClosed
    (hf : StrongConvexOnWith p μ Q f)
    (hf_cont : ContinuousOn f Q)
    (hQ_nonempty : Q.Nonempty) (hQ_closed : IsClosed Q) :
    ∃! xStar : E, xStar ∈ Q ∧ IsMinOn f Q xStar := by
  obtain ⟨ν, hν, hstrong⟩ := hf.exists_pos_strongConvexOn
  exact hstrong.existsUnique_isMinOn_of_isClosed_lowerSemicontinuousOn hν
    hf_cont.lowerSemicontinuousOn hQ_nonempty hQ_closed

end FiniteDimensional
