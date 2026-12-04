/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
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
