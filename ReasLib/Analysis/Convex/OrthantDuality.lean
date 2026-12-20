/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InnerPolarCone
public import ReasLib.Analysis.Normed.Lp.Orthant
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Self-duality of nonnegative orthants

The coordinatewise nonnegative cones in real `ℓ²(I)` and in finite-dimensional
Euclidean space are self-dual under the inner product. Testing a dual vector
against a single-coordinate unit vector forces the corresponding coordinate
to be nonnegative. Conversely, two vectors with all coordinates nonnegative
have a nonnegative inner product.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 6.
-/

public section

open scoped InnerProductSpace

universe u

namespace lp

variable {I : Type u}

/-- A vector is in the dual of the `ℓ²` positive orthant exactly when all
of its coordinates are nonnegative. -/
private theorem mem_innerDual_nonnegativeOrthant_iff (x : lp (fun _ : I ↦ ℝ) 2) :
    x ∈ (ProperCone.innerDual
      ({y : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ y i} : Set (lp (fun _ : I ↦ ℝ) 2)) :
      Set (lp (fun _ : I ↦ ℝ) 2)) ↔ ∀ i, 0 ≤ x i := by
  classical
  constructor
  · intro hx i
    -- Test the dual inequality on the `i`-th standard basis vector of `ℓ²(I, ℝ)`.
    have hvec : lp.single 2 i (1 : ℝ) ∈
        ({y : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ y i} : Set (lp (fun _ : I ↦ ℝ) 2)) := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [lp.single_apply_self] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simpa only [lp.single_apply_ne _ _ _ h] using (le_rfl : (0 : ℝ) ≤ 0)
    have hinner : 0 ≤ ⟪lp.single 2 i (1 : ℝ), x⟫_ℝ := (ProperCone.mem_innerDual.mp hx) hvec
    have hsingle : ⟪lp.single 2 i (1 : ℝ), x⟫_ℝ = ⟪(1 : ℝ), x i⟫_ℝ :=
      lp.inner_single_left (𝕜 := ℝ) i (1 : ℝ) x
    rw [hsingle] at hinner
    simpa only [Real.inner_apply, one_mul] using hinner
  · intro hx
    -- Expand the inner product as a sum of nonnegative coordinate products.
    exact ProperCone.mem_innerDual.mpr <| by
      intro y hy
      rw [lp.inner_eq_tsum]
      exact tsum_nonneg fun i ↦ by
        simpa only [Real.inner_apply] using mul_nonneg (hy i) (hx i)

/-- The coordinatewise nonnegative cone `ℓ²₊(I)` in `ℓ²(I, ℝ)` is self-dual. -/
theorem nonnegativeOrthant_isSelfDual :
    ({x : lp (fun _ : I ↦ ℝ) 2 | ∀ i, 0 ≤ x i} :
      Set (lp (fun _ : I ↦ ℝ) 2)).IsSelfDual := by
  rw [Set.isSelfDual_iff, Set.dualCone_eq_innerDual]
  ext x
  have hiff := mem_innerDual_nonnegativeOrthant_iff (x := x)
  constructor
  · intro hx
    exact hiff.mpr hx
  · intro hx
    exact hiff.mp hx

end lp

namespace EuclideanSpace

/-- A Euclidean vector is in the dual of the positive orthant exactly when
all of its coordinates are nonnegative. -/
private theorem mem_innerDual_nonnegativeOrthant_iff {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ (ProperCone.innerDual (PiLp.nonnegativeOrthant (Fin N)) :
      Set (EuclideanSpace ℝ (Fin N))) ↔
      ∀ i, 0 ≤ x i := by
  constructor
  · intro hx i
    -- Test the dual inequality on the `i`-th Euclidean basis vector.
    have hbasis : EuclideanSpace.basisFun (Fin N) ℝ i ∈
        PiLp.nonnegativeOrthant (Fin N) := by
      rw [PiLp.mem_nonnegativeOrthant_iff]
      intro j
      rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      by_cases h : j = i
      · simpa only [ite_eq_left h] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simpa only [ite_eq_right h] using (le_rfl : (0 : ℝ) ≤ 0)
    calc
      0 ≤ ⟪EuclideanSpace.basisFun (Fin N) ℝ i, x⟫_ℝ :=
        (ProperCone.mem_innerDual.mp hx) hbasis
      _ = x i := EuclideanSpace.basisFun_inner (ι := Fin N) (𝕜 := ℝ) x i
  · intro hx
    -- Expand the Euclidean inner product as a finite sum of nonnegative coordinate products.
    exact ProperCone.mem_innerDual.mpr <| by
      intro y hy
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun i _ ↦ by
        simpa only [Real.inner_apply] using
          mul_nonneg ((PiLp.mem_nonnegativeOrthant_iff y).mp hy i) (hx i)

/-- In the canonical model `ℝ^N = EuclideanSpace ℝ (Fin N)`, the positive orthant is self-dual. -/
theorem nonnegativeOrthant_isSelfDual (N : ℕ) :
    (PiLp.nonnegativeOrthant (Fin N)).IsSelfDual := by
  rw [Set.isSelfDual_iff, Set.dualCone_eq_innerDual]
  ext x
  exact (PiLp.mem_nonnegativeOrthant_iff x).trans
    (mem_innerDual_nonnegativeOrthant_iff x).symm

end EuclideanSpace
