/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Joint upper images of real functions

A vector belongs to the joint upper image when all its coordinates bound the
corresponding function values at one common point. The image is upward closed
and is convex for a family of convex functions on a common convex set.
Nonnegative weighted inequalities pass from the function values to the upper
image. If every positive constant is a simultaneous strict upper bound at
some point, the origin is in the closure.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 3.
-/

public section

/-- The joint upper image consists of coordinatewise bounds for a family of real functions
at a single common witness in `S`. -/
@[expose] def upperImage {X I : Type*} (S : Set X) (g : I → X → ℝ) : Set (I → ℝ) :=
  {u | ∃ x ∈ S, ∀ i, g i x ≤ u i}

namespace upperImage

open scoped BigOperators

/-- Membership in the joint upper image is witnessed by one point of `S` satisfying
all the coordinate bounds. -/
theorem mem_iff {X I : Type*} {S : Set X} {g : I → X → ℝ} {u : I → ℝ} :
    u ∈ upperImage S g ↔ ∃ x ∈ S, ∀ i, g i x ≤ u i :=
  Iff.rfl

/-- The origin belongs to the joint upper image exactly when all component functions
are nonpositive at a common point of `S`. -/
theorem zero_mem_iff {X I : Type*} {S : Set X} {g : I → X → ℝ} :
    0 ∈ upperImage S g ↔ ∃ x ∈ S, ∀ i, g i x ≤ 0 :=
  Iff.rfl

/-- Increasing a coordinatewise bound preserves membership in the joint upper image. -/
theorem mem_of_le {X I : Type*} {S : Set X} {g : I → X → ℝ} {u v : I → ℝ}
    (hu : u ∈ upperImage S g) (huv : u ≤ v) : v ∈ upperImage S g := by
  rcases mem_iff.mp hu with ⟨x, hx, hxu⟩
  exact mem_iff.mpr ⟨x, hx, fun i => (hxu i).trans (huv i)⟩

/-- A finite weighted sum with nonnegative weights is nonnegative throughout the
joint upper image if the weighted sum of function values is nonnegative on `S`. -/
theorem weightedSum_nonneg {X I : Type*} [Fintype I] (S : Set X) (g : I → X → ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hS : ∀ x ∈ S, 0 ≤ ∑ i, w i * g i x)
    {u : I → ℝ} (hu : u ∈ upperImage S g) : 0 ≤ ∑ i, w i * u i := by
  rcases mem_iff.mp hu with ⟨x, hx, hxu⟩
  exact (hS x hx).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hxu i) (hw i))

/-- A common witness with every component strictly below `ε` puts the constant
vector at height `ε` in the joint upper image. -/
theorem const_mem_of_exists_lt {X I : Type*} {S : Set X} {g : I → X → ℝ} {ε : ℝ}
    (h : ∃ x ∈ S, ∀ i, g i x < ε) : (fun _ => ε) ∈ upperImage S g := by
  rcases h with ⟨x, hx, hlt⟩
  exact mem_iff.mpr ⟨x, hx, fun i => (hlt i).le⟩

/-- If every positive threshold strictly bounds all the component functions at some
common point of `S`, the origin belongs to the closure of the joint upper image. -/
theorem zero_mem_closure_of_forall_pos {X I : Type*} {S : Set X} {g : I → X → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, ∀ i, g i x < ε) :
    0 ∈ closure (upperImage S g) := by
  let diagonal : ℝ → I → ℝ := fun ε _ => ε
  have hsubset : diagonal '' Set.Ioi (0 : ℝ) ⊆ upperImage S g := by
    rintro _ ⟨ε, hε, rfl⟩
    exact const_mem_of_exists_lt (h ε hε)
  have hcontinuous : Continuous diagonal := continuous_pi fun _ => continuous_id
  have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  exact closure_mono hsubset
    (image_closure_subset_closure_image hcontinuous ⟨0, hzero, rfl⟩)

end upperImage

/-- The joint upper image of a family of real convex functions on a common convex set
is convex. A point in the upper image bounds every function at a single common witness. -/
theorem ConvexOn.convex_upperImage {E I : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {g : I → E → ℝ} (hS : Convex ℝ S) (hg : ∀ i, ConvexOn ℝ S (g i)) :
    Convex ℝ (upperImage S g) := by
  rintro u ⟨x, hx, hxu⟩ v ⟨y, hy, hyv⟩ a b ha hb hab
  refine ⟨a • x + b • y, hS hx hy ha hb hab, fun i => ?_⟩
  calc
    g i (a • x + b • y) ≤ a * g i x + b * g i y := (hg i).2 hx hy ha hb hab
    _ ≤ a * u i + b * v i :=
      add_le_add (mul_le_mul_of_nonneg_left (hxu i) ha) (mul_le_mul_of_nonneg_left (hyv i) hb)
    _ = (a • u + b • v) i := by simp [smul_eq_mul]
