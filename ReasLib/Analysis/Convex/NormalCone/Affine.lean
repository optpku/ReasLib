/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NormalCone.Inward
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Inward normals to linear level sets

At any point of a level set `L x = b` in a finite-dimensional real
inner-product space, the inward normal cone is the range of the adjoint
of `L`. Both signs of each kernel vector are feasible displacements, so a
normal must be orthogonal to the kernel.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- At a feasible point of a real linear level set `{x | L x = b}` between finite-dimensional
inner product spaces, the inward normal cone is the range of the adjoint of `L`. Its vectors
annihilate the kernel because both signs of each kernel vector are feasible displacements. -/
public theorem normalCone_linearLevelSet
    (L : E →ₗ[ℝ] F) (b : F) {xBar : E} (hxBar : L xBar = b) :
    (inwardNormalCone {x | L x = b} xBar : Set E) = (L.adjoint.range : Set E) := by
  rw [← LinearMap.orthogonal_ker]
  ext g
  change g ∈ inwardNormalCone {x | L x = b} xBar ↔ g ∈ L.ker.orthogonal
  rw [mem_inwardNormalCone_iff, Submodule.mem_orthogonal']
  constructor
  · intro hg y hy
    change L y = 0 at hy
    have hplus : xBar + y ∈ ({x | L x = b} : Set E) := by
      change L (xBar + y) = b
      simp [hxBar, hy]
    have hminus : xBar + -y ∈ ({x | L x = b} : Set E) := by
      change L (xBar + -y) = b
      simp [hxBar, hy]
    have hpos : 0 ≤ inner ℝ g y := by
      simpa using hg (xBar + y) hplus
    have hneg : inner ℝ g y ≤ 0 := by
      simpa using hg (xBar + -y) hminus
    exact le_antisymm hneg hpos
  · intro hg x hx
    have hxker : x - xBar ∈ L.ker := by
      change L x = b at hx
      change L (x - xBar) = 0
      simp [hx, hxBar]
    rw [hg (x - xBar) hxker]
