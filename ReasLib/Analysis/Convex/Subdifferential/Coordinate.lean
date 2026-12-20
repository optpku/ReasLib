/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import Mathlib.LinearAlgebra.Matrix.Dual
import ReasLib.Analysis.Convex.SubdifferentialExistence

/-!
# Subgradients in real coordinates

The dot-product equivalence identifies algebraic dual functionals on a finite real
coordinate space with coordinate vectors. The set of functionals satisfying the
subgradient inequality is nonempty exactly when its pullback along this equivalence
is nonempty. In particular, a convex extended-real function has a coordinate
supporting slope at a finite-valued point in the relative interior of its effective
domain.

The zero coordinate slope satisfies the subgradient inequality exactly at global
minimizers.
-/

public section

open scoped BigOperators

namespace ERealFunction

/-- An algebraic supporting slope exists exactly when a coordinate supporting slope exists. -/
theorem slopeSet_nonempty_iff_coordinate {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    (subgradientInequalitySet f x).Nonempty ↔
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x).Nonempty :=
  (dotProductEquiv ℝ (Fin n)).surjective.nonempty_preimage.symm

/-- A convex extended-real function has a coordinate supporting slope at a finite-valued
point in the relative interior of its effective domain. -/
theorem coordinateSlopeSet_nonempty_of_mem_ri {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hconv : ConvexFunction f)
    (hri : x ∈ euclideanRelativeInterior_fin n (_root_.effectiveDomain Set.univ f))
    (_hfinite : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x).Nonempty := by
  have hx : x ∈ intrinsicInterior ℝ (effective_domain f) := by
    simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] using hri
  obtain ⟨g, hg⟩ := subdifferential_nonempty_at_relativeInterior_point f x
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hconv) hx
  exact (slopeSet_nonempty_iff_coordinate f x).1
    ⟨g, (mem_subdifferential_iff_mem_inequalitySet.mp hg).2⟩

/-- The zero coordinate slope supports an extended-real function at a point exactly when
that point minimizes the function globally. -/
theorem zero_mem_coordinateSlopes_iff {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    (0 : Fin n → ℝ) ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ↔
      ∀ z : Fin n → ℝ, f x ≤ f z := by
  simpa only [Set.mem_preimage, map_zero, isMinOn_univ_iff] using
    (isMinOn_univ_iff_zero_mem_subgradientInequalitySet f x).symm

end ERealFunction
