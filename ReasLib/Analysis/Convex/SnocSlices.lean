/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith

/-!
# Convex hulls of coordinate slices

Appending a zero coordinate defines a linear embedding and appending a one
defines an affine embedding. For two nonempty convex sets embedded at heights
zero and one, the section of their joint convex hull at height `t ∈ [0, 1]`
consists of the weighted combinations of their points with weights `1 - t`
and `t`.
-/

@[expose] public section

namespace Fin

/-- The linear map that appends zero to a real coordinate vector. -/
def snocZeroLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := fun x ↦ Fin.snoc x 0
  map_add' x y := by
    -- Check additivity on the prefix coordinates and on the appended zero coordinate.
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp
    · simp
  map_smul' a x := by
    -- Scalar multiplication behaves identically on the prefix and keeps the last coordinate zero.
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp
    · simp

/-- `snocZeroLinear` evaluates to `Fin.snoc x 0`. -/
@[simp] lemma snocZeroLinear_apply {n : ℕ} (x : Fin n → ℝ) :
    snocZeroLinear n x = Fin.snoc x 0 := by
  rfl

/-- The affine map that appends one to a real coordinate vector, with linear part given by zero extension. -/
def snocOneAffine (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := fun x ↦ Fin.snoc x 1
  linear := snocZeroLinear n
  map_vadd' p v := by
    -- The affine map shares the same linear part on the prefix coordinates and fixes the last
    -- coordinate at `1`.
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [snocZeroLinear]
    · simp [snocZeroLinear]

/-- `snocOneAffine` evaluates to `Fin.snoc x 1`. -/
@[simp] lemma snocOneAffine_apply {n : ℕ} (x : Fin n → ℝ) :
    snocOneAffine n x = Fin.snoc x 1 := by
  rfl

/-- `Fin.snoc` carries a weighted prefix combination to the corresponding
ambient weighted combination of the two boundary slices. -/
lemma snoc_weighted_sum {n : ℕ} (x0 x1 : Fin n → ℝ) (t : ℝ) :
    Fin.snoc ((1 - t) • x0 + t • x1) t =
      (1 - t) • Fin.snoc x0 0 + t • Fin.snoc x1 1 := by
  -- Check the identity on the prefix coordinates and on the new last coordinate separately.
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · -- On prefix coordinates, `Fin.snoc` is just the original weighted sum.
    simp [sub_eq_add_neg]
  · -- On the last coordinate, the boundary slices contribute `0` and `1`.
    simp

/-- Let `A` and `B` be convex, nonempty prefix sets. At height `0 ≤ t ≤ 1`,
`Fin.snoc x t` lies in the convex hull of the slices of `A` at zero and `B` at one
if and only if `x` is a weighted combination of points in `A` and `B` with
respective weights `1 - t` and `t`. -/
lemma snoc_mem_convexHullSlices_iff {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hA_nonempty : A.Nonempty) (hB_nonempty : B.Nonempty)
    {x : Fin n → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((Fin.snoc x t : Fin (n + 1) → ℝ)) ∈
        convexHull ℝ
          (((fun z : Fin n → ℝ ↦ Fin.snoc z 0) '' A) ∪
            ((fun z : Fin n → ℝ ↦ Fin.snoc z 1) '' B)) ↔
      ∃ x0 ∈ A, ∃ x1 ∈ B, x = (1 - t) • x0 + t • x1 := by
  let s0 : Set (Fin (n + 1) → ℝ) := (fun z : Fin n → ℝ ↦ Fin.snoc z 0) '' A
  let s1 : Set (Fin (n + 1) → ℝ) := (fun z : Fin n → ℝ ↦ Fin.snoc z 1) '' B
  have hs0 : convexHull ℝ s0 = s0 := by
    -- The `snoc 0` image of a convex set is convex, so its hull collapses back to the image.
    calc
      convexHull ℝ s0 = snocZeroLinear n '' convexHull ℝ A := by
        have hmap : (snocZeroLinear n : (Fin n → ℝ) → Fin (n + 1) → ℝ) =
            (fun z : Fin n → ℝ ↦ (Fin.snoc z (0 : ℝ) : Fin (n + 1) → ℝ)) := by
          funext z
          exact snocZeroLinear_apply z
        simpa only [s0, hmap] using ((snocZeroLinear n).image_convexHull A).symm
      _ = snocZeroLinear n '' A := by
        rw [hA.convexHull_eq]
      _ = s0 := by
        ext y
        simp [s0, snocZeroLinear_apply]
  have hs1 : convexHull ℝ s1 = s1 := by
    -- The same normalization works for the affine `snoc 1` branch.
    calc
      convexHull ℝ s1 = snocOneAffine n '' convexHull ℝ B := by
        have hmap : (snocOneAffine n : (Fin n → ℝ) → Fin (n + 1) → ℝ) =
            (fun z : Fin n → ℝ ↦ (Fin.snoc z (1 : ℝ) : Fin (n + 1) → ℝ)) := by
          funext z
          exact snocOneAffine_apply z
        simpa only [s1, hmap] using ((snocOneAffine n).image_convexHull B).symm
      _ = snocOneAffine n '' B := by
        rw [hB.convexHull_eq]
      _ = s1 := by
        ext y
        simp [s1, snocOneAffine_apply]
  constructor
  · intro hx
    have hs0_nonempty : s0.Nonempty := by
      simpa [s0] using
        hA_nonempty.image (fun z : Fin n → ℝ ↦ (Fin.snoc z (0 : ℝ) : Fin (n + 1) → ℝ))
    have hs1_nonempty : s1.Nonempty := by
      simpa [s1] using
        hB_nonempty.image (fun z : Fin n → ℝ ↦ (Fin.snoc z (1 : ℝ) : Fin (n + 1) → ℝ))
    have hxJoin : Fin.snoc x t ∈ convexJoin ℝ s0 s1 := by
      -- Rewrite the hull of the union to the convex join of the two already-convex branches.
      rw [convexHull_union hs0_nonempty hs1_nonempty, hs0, hs1] at hx
      exact hx
    rw [mem_convexJoin] at hxJoin
    rcases hxJoin with ⟨y0, ⟨x0, hx0, rfl⟩, y1, ⟨x1, hx1, rfl⟩, hseg⟩
    rw [segment_eq_image_lineMap] at hseg
    rcases hseg with ⟨θ, hθ_mem, hline⟩
    have hθ : θ = t := by
      -- Reading the last coordinate pins down the segment parameter uniquely.
      have hlast := congrArg (fun y : Fin (n + 1) → ℝ ↦ y (Fin.last n)) hline
      simp [AffineMap.lineMap_apply_module] at hlast
      simpa using hlast
    refine ⟨x0, hx0, x1, hx1, ?_⟩
    ext i
    -- Once the segment parameter is identified with `t`, the prefix coordinates give the
    -- weighted decomposition of `x`.
    have hi := congrArg (fun y : Fin (n + 1) → ℝ ↦ y i.castSucc) hline
    simpa [AffineMap.lineMap_apply_module, hθ, Pi.smul_apply, smul_eq_mul] using hi.symm
  · rintro ⟨x0, hx0, x1, hx1, rfl⟩
    have hseg :
        Fin.snoc ((1 - t) • x0 + t • x1) t ∈ segment ℝ (Fin.snoc x0 0) (Fin.snoc x1 1) := by
      -- The ambient weighted sum is the segment point with coefficients `1 - t` and `t`.
      refine ⟨1 - t, t, by linarith, ht0, by linarith, ?_⟩
      simpa using (snoc_weighted_sum x0 x1 t).symm
    have hxJoin :
        Fin.snoc ((1 - t) • x0 + t • x1) t ∈ convexJoin ℝ s0 s1 := by
      -- The two endpoint witnesses put the whole segment inside the join of the boundary slices.
      rw [mem_convexJoin]
      exact ⟨Fin.snoc x0 0, ⟨x0, hx0, rfl⟩, Fin.snoc x1 1, ⟨x1, hx1, rfl⟩, hseg⟩
    -- The convex join sits inside the hull of the union of the two boundary slices.
    exact (convexJoin_subset_convexHull s0 s1) hxJoin

end Fin
