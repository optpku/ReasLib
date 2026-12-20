/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Coordinate representation of real linear functionals

`dotProductStrongDual` sends a finite real coefficient family to the
continuous linear functional given by dot product. Every continuous linear
functional on `Fin n → ℝ` has this form, with coefficients obtained by
evaluating the functional on the standard coordinate vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 2, Section 2.7.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 11.
-/

open scoped BigOperators Matrix

@[expose] public section

/-- The continuous linear functional with coefficients `c` is the sum of the coordinate
projections scaled by `c`. -/
noncomputable def dotProductStrongDual {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    StrongDual ℝ (ι → ℝ) :=
  ∑ i, c i • ContinuousLinearMap.proj i

/-- The continuous linear functional `dotProductStrongDual c` evaluates at `x` as `c ⬝ᵥ x`. -/
lemma dotProductStrongDual_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (c x : ι → ℝ) :
    dotProductStrongDual c x = c ⬝ᵥ x := by
  simp [dotProductStrongDual, dotProduct]

/-- Every continuous linear functional on `Fin n → ℝ` is the dot product with a coefficient
vector, simultaneously at every input. -/
lemma strongDual_eq_dotProduct_fin {n : ℕ} (l : StrongDual ℝ (Fin n → ℝ)) :
    ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, l x = c ⬝ᵥ x := by
  let c : Fin n → ℝ := fun i ↦ l (Pi.single i 1)
  refine ⟨c, ?_⟩
  intro x
  have hx : x = ∑ i, x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  calc
    l x = l (∑ i, x i • Pi.single i 1) := congrArg l hx
    _ = ∑ i, l (x i • Pi.single i 1) := by rw [map_sum]
    _ = ∑ i, x i * l (Pi.single i 1) := by simp
    _ = ∑ i, l (Pi.single i 1) * x i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [mul_comm]
    _ = c ⬝ᵥ x := by
          simp [c, dotProduct]

/-- A continuous linear functional on `ℝ^n` evaluates by dot product with its values on the
coordinate unit vectors. -/
theorem ContinuousLinearMap.apply_eq_dotProduct_single {n : Nat}
    (g : StrongDual ℝ (Fin n → ℝ)) :
    ∀ x : Fin n → ℝ, g x = x ⬝ᵥ (fun i => g (Pi.single i 1)) := by
  obtain ⟨b, hb⟩ := strongDual_eq_dotProduct_fin g
  have hcoeff : (fun i => g (Pi.single i 1)) = b := by
    funext i
    rw [hb, dotProduct_single_one]
  intro x
  rw [hcoeff, hb, dotProduct_comm]
