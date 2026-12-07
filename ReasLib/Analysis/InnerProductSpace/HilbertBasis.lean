/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Hilbert bases and separability

A subset of a real Hilbert space indexes a Hilbert basis via its inclusion
exactly when it is orthonormal and its algebraic span is dense.
A real Hilbert space is separable exactly when it admits such a basis indexed
by a countable subset.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

public section

open TopologicalSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inclusion of a subset of a real Hilbert space is the underlying family of a
Hilbert basis exactly when the inclusion is orthonormal and its real algebraic span is dense. -/
theorem HilbertBasis.exists_coe_eq_subtype_iff [CompleteSpace E] (C : Set E) :
    (∃ b : HilbertBasis C ℝ E, ⇑b = ((↑) : C → E)) ↔
      Orthonormal ℝ ((↑) : C → E) ∧
        (Submodule.span ℝ C).topologicalClosure = ⊤ := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨hb ▸ b.orthonormal, ?_⟩
    simpa only [hb, Subtype.range_coe] using b.dense_span
  · rintro ⟨horth, hdense⟩
    have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range ((↑) : C → E))).topologicalClosure := by
      rw [Subtype.range_coe, hdense]
    exact ⟨HilbertBasis.mk horth hspan, HilbertBasis.coe_mk horth hspan⟩

/-- A real Hilbert space is separable exactly when it has a countable orthonormal basis,
expressed as a countable subset whose inclusion is the underlying family of a Hilbert basis. -/
theorem separableSpace_iff_exists_countable_hilbertBasis [CompleteSpace E] :
    SeparableSpace E ↔
      ∃ C : Set E, C.Countable ∧ ∃ b : HilbertBasis C ℝ E, ⇑b = ((↑) : C → E) := by
  constructor
  · intro hsep
    obtain ⟨C, b, hb⟩ := exists_hilbertBasis ℝ E
    have horth : Orthonormal ℝ ((↑) : C → E) := hb ▸ b.orthonormal
    have hdisjoint : C.PairwiseDisjoint (fun x : E => Metric.ball x (1 / 2)) := by
      intro x hx y hy hxy
      have hxy' : (⟨x, hx⟩ : C) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
      have hdist : dist x y * dist x y = 1 * 1 + 1 * 1 := by
        rw [dist_eq_norm, norm_sub_sq_eq_norm_sq_add_norm_sq_real (horth.inner_eq_zero hxy'),
          horth.norm_eq_one ⟨x, hx⟩, horth.norm_eq_one ⟨y, hy⟩]
      apply Metric.ball_disjoint_ball
      by_contra! hlt
      have hmul := mul_nonneg (show 0 ≤ 1 - dist x y by linarith)
        (show 0 ≤ 1 + dist x y from add_nonneg zero_le_one dist_nonneg)
      nlinarith
    have hcount : C.Countable :=
      @Set.PairwiseDisjoint.countable_of_isOpen E _ hsep E _ _ hdisjoint
        (fun _ _ => Metric.isOpen_ball)
        (fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩)
    exact ⟨C, hcount, b, hb⟩
  · rintro ⟨C, hC, b, hb⟩
    have hspan : (Submodule.span ℝ C).topologicalClosure = ⊤ := by
      simpa only [hb, Subtype.range_coe] using b.dense_span
    have hdense : Dense (Submodule.span ℝ C : Set E) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hspan, Submodule.top_coe]
    exact hdense.isSeparable_iff.mp (hC.isSeparable.span (R := ℝ))

/-- The finite sum of the Hilbert-basis coordinates of `x` over `F` has norm at most `‖x‖`. -/
theorem HilbertBasis.norm_sum_repr_smul_le
    {ι : Type*} [CompleteSpace E] (b : HilbertBasis ι ℝ E) (F : Finset ι) (x : E) :
    ‖(Finset.sum F fun j ↦
        (b.repr x j) • (b j : E) : E)‖ ≤ ‖x‖ := by
  classical
  let c : lp (fun _ : ι ↦ ℝ) 2 := b.repr x
  let m : ι → ℝ := fun j ↦ if j ∈ F then 1 else 0
  have hmul :
      ∀ j : ι, ‖ContinuousLinearMap.mul ℝ ℝ (m j)‖ ≤ 1 := by
    intro j
    -- The coordinate multiplier is either `0` or `1`, so its operator norm is at most `1`.
    rw [ContinuousLinearMap.opNorm_mul_apply]
    by_cases hj : j ∈ F
    · simp [m, hj]
    · simp [m, hj]
  let D : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
    lp.mapCLM 2 (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (m j)) zero_le_one hmul
  let y : E := b.repr.symm (D c)
  let eSub : ι → E := fun j ↦
    (if j ∈ F then b.repr x j else 0) •
      (b j : E)
  have hsum :
      (Finset.sum F fun j ↦
          (b.repr x j) • (b j : E) : E) =
        Finset.sum F eSub := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [eSub, hj]
  have hdiagSubtype :
      HasSum
        (fun j : ι ↦ (D c j) • (b j : E))
        y := by
    -- Expand the truncated coordinate vector back in the right Hilbert basis.
    simpa [c, y] using b.hasSum_repr_symm (D c)
  have hdiagSub :
      HasSum eSub y := by
    -- Rewrite the diagonal truncation as the explicit finite-coordinate projection.
    refine HasSum.congr_fun hdiagSubtype ?_
    intro j
    have hDc :
        D c j =
          if j ∈ F then b.repr x j else 0 := by
      -- Unfold the diagonal truncation on the `j`-th coordinate.
      simp [D, c, m]
    simpa [eSub] using congrArg (fun a : ℝ ↦ a • (b j : E)) hDc.symm
  have hfiniteSub : HasSum eSub (Finset.sum F eSub) := by
    -- A function supported on `F` sums to the finite right-basis projection over `F`.
    refine hasSum_sum_of_ne_finset_zero ?_
    intro j hj
    simp [eSub, hj]
  have hySub :
      y = Finset.sum F eSub := by
    -- The diagonal truncation and the explicit finite-coordinate projection have the same series.
    exact hdiagSub.unique hfiniteSub
  have hDnorm : ‖D‖ ≤ 1 := by
    -- The coordinatewise truncation is a contraction on `ℓ²`.
    exact lp.norm_mapCLM_le 2
      (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (m j))
      zero_le_one
      hmul
  have hc : ‖c‖ = ‖x‖ := by
    -- `c` is exactly the right-basis coefficient vector of `x`.
    simp [c]
  calc
    ‖(Finset.sum F fun j ↦
          (b.repr x j) • (b j : E) : E)‖
        = ‖(Finset.sum F eSub : E)‖ := by
          rw [hsum]
    _ = ‖y‖ := by
          rw [← hySub]
    _ = ‖D c‖ := by
          simp [y]
    _ ≤ ‖D‖ * ‖c‖ := by
          exact D.le_opNorm c
    _ ≤ 1 * ‖c‖ := by
          exact mul_le_mul_of_nonneg_right hDnorm (norm_nonneg c)
    _ = ‖x‖ := by
          simp [hc]
