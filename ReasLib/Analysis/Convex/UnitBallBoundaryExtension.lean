/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# Convex extensions of unit sphere data

A real function on the unit sphere extends by zero inside the unit ball and
positive infinity outside the closed ball. Its effective domain is the closed
unit ball. For nonnegative sphere data in a strictly convex real normed space,
the finite part of the extension is convex. For nonnegative data in any real
normed space, the extension is lower semicontinuous exactly when the sphere
data vanish everywhere.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 3.
-/

public section

noncomputable section

universe u

open scoped WithTopConvexAnalysis

namespace WithTopConvexAnalysis

variable {E : Type u} [NormedAddCommGroup E]

/-- The extension of a real-valued unit sphere datum `φ` is `0` on the open unit ball,
equals `φ` on the unit sphere, and is `⊤` outside the closed unit ball. -/
@[expose] def unitBallBoundaryExtension (φ : Metric.sphere (0 : E) 1 → ℝ) : E → WithTop ℝ :=
  let _ : DecidablePred fun x : E ↦ x ∈ Metric.sphere (0 : E) 1 := Classical.decPred _
  fun x ↦
    if ‖x‖ < 1 then
      (0 : WithTop ℝ)
    else if hs : x ∈ Metric.sphere (0 : E) 1 then
      (φ ⟨x, hs⟩ : WithTop ℝ)
    else
      ⊤

/-- On the open unit ball, `unitBallBoundaryExtension φ` takes the value `0`. -/
-- Proof sketch: unfold `unitBallBoundaryExtension` and simplify the first `if` with the strict
-- inequality hypothesis.
theorem unitBallBoundaryExtension_eq_zero_of_norm_lt_one
    {φ : Metric.sphere (0 : E) 1 → ℝ} {x : E} (hx : ‖x‖ < 1) :
    unitBallBoundaryExtension φ x = 0 := by
  -- The open-ball branch of the definition applies immediately.
  simp [unitBallBoundaryExtension, hx]

/-- At a point of the unit sphere, the extension agrees with the prescribed boundary value. -/
theorem unitBallBoundaryExtension_apply_sphere
    (φ : Metric.sphere (0 : E) 1 → ℝ) (z : Metric.sphere (0 : E) 1) :
    unitBallBoundaryExtension φ (z : E) = (φ z : WithTop ℝ) := by
  have hz : ‖(z : E)‖ = 1 := mem_sphere_zero_iff_norm.1 z.property
  simp only [unitBallBoundaryExtension, hz, lt_self_iff_false, ite_false, dite_eq_left z.property]

/-- Outside the closed unit ball, the unit ball boundary extension takes the value `⊤`. -/
theorem unitBallBoundaryExtension_eq_top_of_not_mem_closedBall
    {φ : Metric.sphere (0 : E) 1 → ℝ} {x : E} (hx : x ∉ Metric.closedBall (0 : E) 1) :
    unitBallBoundaryExtension φ x = ⊤ := by
  -- Outside the closed ball, the point is neither in the open ball nor on the sphere.
  have hlt : ¬ ‖x‖ < 1 := by
    intro hlt
    apply hx
    exact mem_closedBall_zero_iff.2 hlt.le
  have hne : ‖x‖ ≠ 1 := by
    intro hnorm
    apply hx
    exact mem_closedBall_zero_iff.2 hnorm.le
  simp [unitBallBoundaryExtension, hlt, hne]

/-- The effective domain of the unit ball boundary extension is exactly the closed unit ball. -/
theorem mem_dom_unitBallBoundaryExtension_iff
    {φ : Metric.sphere (0 : E) 1 → ℝ} {x : E} :
    x ∈ dom (unitBallBoundaryExtension φ) ↔ x ∈ Metric.closedBall (0 : E) 1 := by
  constructor
  · intro hxdom
    -- Finite values occur only on the open ball or on the sphere.
    by_cases hlt : ‖x‖ < 1
    · exact mem_closedBall_zero_iff.2 hlt.le
    · by_cases hs : x ∈ Metric.sphere (0 : E) 1
      · exact mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hs).le
      · exfalso
        have hnotB : x ∉ Metric.closedBall (0 : E) 1 := by
          intro hxB
          have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hxB
          rcases lt_or_eq_of_le hle with hlt' | hnorm
          · exact hlt hlt'
          · exact hs (mem_sphere_zero_iff_norm.2 hnorm)
        have htop : unitBallBoundaryExtension φ x = ⊤ :=
          unitBallBoundaryExtension_eq_top_of_not_mem_closedBall (φ := φ) hnotB
        simp [withTopEffectiveDomain, htop] at hxdom
  · intro hxB
    -- On the closed ball, the value is either `0` or a finite boundary value.
    have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hxB
    by_cases hlt : ‖x‖ < 1
    · simp [withTopEffectiveDomain, unitBallBoundaryExtension, hlt]
    · have hnorm : ‖x‖ = 1 := le_antisymm hle (le_of_not_gt hlt)
      have hs : x ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hnorm
      have hvalue : unitBallBoundaryExtension φ x = (φ ⟨x, hs⟩ : WithTop ℝ) :=
        unitBallBoundaryExtension_apply_sphere φ ⟨x, hs⟩
      simp [withTopEffectiveDomain, hvalue]

/-- The finite real part of the unit ball boundary extension is nonnegative on the closed unit ball
when the boundary datum is pointwise nonnegative. -/
theorem zero_le_withTopRealPart_unitBallBoundaryExtension
    {φ : Metric.sphere (0 : E) 1 → ℝ} (hφ_nonneg : ∀ z : Metric.sphere (0 : E) 1, 0 ≤ φ z)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    0 ≤ withTopRealPart (unitBallBoundaryExtension φ) x := by
  -- On the closed ball, the value is either the interior value `0` or the boundary datum `φ x`.
  have hxdom : x ∈ dom (unitBallBoundaryExtension φ) :=
    (mem_dom_unitBallBoundaryExtension_iff (φ := φ)).2 hx
  by_cases hlt : ‖x‖ < 1
  · have hwithtop : (0 : WithTop ℝ) ≤ unitBallBoundaryExtension φ x := by
      simp [unitBallBoundaryExtension_eq_zero_of_norm_lt_one (φ := φ) hlt]
    exact (le_withTopRealPart_iff hxdom).2 hwithtop
  · have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have hnorm : ‖x‖ = 1 := le_antisymm hle (le_of_not_gt hlt)
    have hs : x ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hnorm
    have hwithtop : (0 : WithTop ℝ) ≤ unitBallBoundaryExtension φ x := by
      have hvalue : unitBallBoundaryExtension φ x = (φ ⟨x, hs⟩ : WithTop ℝ) :=
        unitBallBoundaryExtension_apply_sphere φ ⟨x, hs⟩
      rw [hvalue]
      exact_mod_cast hφ_nonneg ⟨x, hs⟩
    exact (le_withTopRealPart_iff hxdom).2 hwithtop

/-- If the boundary datum vanishes on the unit sphere, its extension vanishes on the closed unit ball. -/
theorem unitBallBoundaryExtension_eq_zero_of_mem_closedBall
    {φ : Metric.sphere (0 : E) 1 → ℝ} (hzero : ∀ z : Metric.sphere (0 : E) 1, φ z = 0)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    unitBallBoundaryExtension φ x = 0 := by
  -- Boundary points use the vanishing boundary datum, while interior points already have value `0`.
  by_cases hlt : ‖x‖ < 1
  · exact unitBallBoundaryExtension_eq_zero_of_norm_lt_one (φ := φ) hlt
  · have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have hnorm : ‖x‖ = 1 := le_antisymm hle (le_of_not_gt hlt)
    have hs : x ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hnorm
    have hvalue : unitBallBoundaryExtension φ x = (φ ⟨x, hs⟩ : WithTop ℝ) :=
      unitBallBoundaryExtension_apply_sphere φ ⟨x, hs⟩
    simp [hvalue, hzero ⟨x, hs⟩]

/-- For a nonnegative datum on the unit sphere of a strictly convex real normed space, the finite
real part of the extension is convex on its effective domain, which is the closed unit ball. -/
-- Proof sketch: compute `dom (unitBallBoundaryExtension φ)` as the closed unit ball. Then verify
-- Jensen's inequality for `withTopRealPart (unitBallBoundaryExtension φ)` on that domain, using
-- that the interior value is `0` while the boundary datum is nonnegative.
theorem unitBallBoundaryExtension_convex_and_effectiveDomain
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (φ : Metric.sphere (0 : E) 1 → ℝ) (hφ_nonneg : ∀ z : Metric.sphere (0 : E) 1, 0 ≤ φ z) :
    ConvexOn ℝ (dom (unitBallBoundaryExtension φ))
      (withTopRealPart (unitBallBoundaryExtension φ)) ∧
      dom (unitBallBoundaryExtension φ) = Metric.closedBall (0 : E) 1 := by
  have hdom : dom (unitBallBoundaryExtension φ) = Metric.closedBall (0 : E) 1 := by
    ext x
    exact mem_dom_unitBallBoundaryExtension_iff (φ := φ)
  refine ⟨?_, hdom⟩
  rw [hdom]
  constructor
  · exact convex_closedBall (0 : E) 1
  · intro x hx y hy a b ha hb hab
    -- The endpoint and diagonal cases reduce to tautological equalities.
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1]
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        simp [hb0, ha1]
      · by_cases hxy : x = y
        · subst hxy
          have hcombo : a • x + b • x = x := by
            calc
              a • x + b • x = (a + b) • x := by rw [← add_smul]
              _ = x := by simp [hab]
          rw [hcombo, ← add_smul]
          simp [hab]
        · -- A strict convex combination of distinct points of the closed ball is interior.
          have hxa : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
          have hya : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
          have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hcombo_norm : ‖a • x + b • y‖ < 1 :=
            norm_combo_lt_of_ne hxa hya hxy ha_pos hb_pos hab
          have hcombo_zero :
              withTopRealPart (unitBallBoundaryExtension φ) (a • x + b • y) = 0 := by
            simp [withTopRealPart,
              unitBallBoundaryExtension_eq_zero_of_norm_lt_one (φ := φ) hcombo_norm]
          rw [hcombo_zero]
          exact add_nonneg
            (smul_nonneg ha
              (zero_le_withTopRealPart_unitBallBoundaryExtension
                (φ := φ) hφ_nonneg hx))
            (smul_nonneg hb
              (zero_le_withTopRealPart_unitBallBoundaryExtension
                (φ := φ) hφ_nonneg hy))

/-- In a real normed space, the extension of a nonnegative unit sphere datum is lower semicontinuous
exactly when the datum vanishes on the sphere. -/
-- Proof sketch: if `φ = 0`, the function is the indicator of the closed unit ball. Conversely,
-- approach a boundary point by points from the open unit ball where the function is `0`, and use
-- semicontinuity plus the nonnegativity of `φ`.
theorem unitBallBoundaryExtension_lowerSemicontinuous_iff_eq_zero
    [NormedSpace ℝ E]
    (φ : Metric.sphere (0 : E) 1 → ℝ) (hφ_nonneg : ∀ z : Metric.sphere (0 : E) 1, 0 ≤ φ z) :
    LowerSemicontinuous (unitBallBoundaryExtension φ) ↔ ∀ z : Metric.sphere (0 : E) 1, φ z = 0 := by
  constructor
  · intro hlsc z
    -- The closed zero-sublevel contains the open ball, hence also its closure, which reaches
    -- every boundary point.
    let Z : Set E := (unitBallBoundaryExtension φ) ⁻¹' Set.Iic (0 : WithTop ℝ)
    have hZ_closed : IsClosed Z :=
      (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) 0
    have hball_subset : Metric.ball (0 : E) 1 ⊆ Z := by
      intro x hx
      have hnorm : ‖x‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hval := unitBallBoundaryExtension_eq_zero_of_norm_lt_one (φ := φ) hnorm
      simp [Z, Set.mem_preimage, hval]
    have hclosure_subset : closure (Metric.ball (0 : E) 1) ⊆ Z :=
      closure_minimal hball_subset hZ_closed
    have hz_closure : (z : E) ∈ closure (Metric.ball (0 : E) 1) := by
      rw [closure_ball (0 : E) one_ne_zero]
      exact mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 z.2).le
    have hz_mem : (z : E) ∈ Z := hclosure_subset hz_closure
    have hboundary := unitBallBoundaryExtension_apply_sphere φ z
    have hφ_le : φ z ≤ 0 := by
      simpa [Z, Set.mem_preimage, hboundary] using hz_mem
    exact le_antisymm hφ_le (hφ_nonneg z)
  · intro hzero
    -- When the boundary datum vanishes, each finite sublevel set is either `∅` or the closed
    -- unit ball, and the `⊤`-sublevel is all of space.
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    · rcases WithTop.ne_top_iff_exists.1 hy with ⟨r, rfl⟩
      rcases lt_or_ge r 0 with hr | hr
      · have hpreimage :
            (unitBallBoundaryExtension φ) ⁻¹' Set.Iic (r : WithTop ℝ) = ∅ := by
            ext x
            by_cases hx : x ∈ Metric.closedBall (0 : E) 1
            · have hval :=
                unitBallBoundaryExtension_eq_zero_of_mem_closedBall (φ := φ) hzero hx
              simp [Set.mem_preimage, hval, not_le_of_gt hr]
            · have htop :=
                unitBallBoundaryExtension_eq_top_of_not_mem_closedBall (φ := φ) hx
              simp [Set.mem_preimage, htop]
        exact hpreimage ▸ (isClosed_empty : IsClosed (∅ : Set E))
      · have hpreimage :
              (unitBallBoundaryExtension φ) ⁻¹' Set.Iic (r : WithTop ℝ) = Metric.closedBall (0 : E) 1 := by
            ext x
            by_cases hx : x ∈ Metric.closedBall (0 : E) 1
            · have hval :=
                unitBallBoundaryExtension_eq_zero_of_mem_closedBall (φ := φ) hzero hx
              simp [Set.mem_preimage, hx, hval, hr]
            · have htop :=
                unitBallBoundaryExtension_eq_top_of_not_mem_closedBall (φ := φ) hx
              simp [Set.mem_preimage, hx, htop]
        exact hpreimage ▸ Metric.isClosed_closedBall

end WithTopConvexAnalysis
