/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Epigraph
public import ReasLib.Analysis.Convex.RightScalarMultiple
public import ReasLib.Analysis.Convex.RecessionFunction
import ReasLib.Analysis.Convex.Polyhedral.Recession
import ReasLib.Analysis.Convex.Polyhedral.CoordinateOperations
import ReasLib.Analysis.Convex.Polyhedral.Function.Indicator
import ReasLib.Analysis.Convex.HomogeneousHull.Closure
import ReasLib.Analysis.Convex.EpigraphHull.Recession

/-!
# Right scaling and recession of polyhedral convex functions

A proper polyhedral convex function stays polyhedral under nonnegative right
scalar multiplication. Positive scaling dilates its epigraph, and zero scaling
gives the extended indicator of the origin. Its recession function is also
polyhedral, since its epigraph is the recession cone of the original epigraph.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

public section

open scoped Pointwise

/-- The recession cone of the appended real epigraph of a proper convex function
is the appended real epigraph of its recession function. -/
private lemma rayRecessionConeAppendedEpigraph
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hconv : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    Set.rayRecessionCone ℝ (prodLinearEquiv_append_coord n '' epigraph Set.univ f) =
      prodLinearEquiv_append_coord n '' epigraph Set.univ (recessionFunctionEReal f) := by
  have hrec := rayRecessionCone_epigraph_eq_epigraph_k
    (f := fun _ : Fin 1 => f) (k := recessionFunctionEReal f)
    (fun _ => convex_epigraph_of_convexFunctionOn hconv) (fun _ => hproper)
    (fun _ => recessionFunctionEReal_eq_sSup_unrestricted f) 0
  rw [Set.rayRecessionCone_image_linearEquiv, hrec]

/-- A proper convex function takes a value below `⊤`. -/
private lemma existsNonTopValueOfProper
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    ∃ x, f x ≠ (⊤ : EReal) := by
  rcases properConvexFunctionOn_exists_finite_point (n := n) (f := f) hproper with
    ⟨x0, r0, hx0⟩
  refine ⟨x0, ?_⟩
  rw [hx0]
  exact EReal.coe_ne_top r0

/-- At positive scale, the right scalar multiple of a proper polyhedral convex
function has a polyhedral appended epigraph. -/
private lemma polyhedralAppendedEpigraphRightScalarMultipleOfPos
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hfpoly : IsPolyhedralConvexFunction n f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {lam : ℝ} (hlam : 0 < lam) :
    IsPolyhedralConvexSet (n + 1)
      (prodLinearEquiv_append_coord n '' epigraph Set.univ (rightScalarMultiple f lam)) := by
  rw [← smul_embedded_epigraph_eq_embedded_epigraph_rightScalarMultiple hproper.1 hlam]
  exact hfpoly.2.smul lam

/-- The zero right scalar multiple of a proper polyhedral convex function is polyhedral. -/
private lemma polyhedralRightScalarMultipleZero
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hfpoly : IsPolyhedralConvexFunction n f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    IsPolyhedralConvexFunction n (rightScalarMultiple f 0) := by
  rw [rightScalarMultiple_zero_eq_extendedIndicator hfpoly.1 (existsNonTopValueOfProper hproper)]
  exact (isPolyhedralConvexSet_singleton_zero (m := n)).extendedIndicator

/-- Each nonnegative right scalar multiple of a proper polyhedral convex function is polyhedral. -/
theorem IsPolyhedralConvexFunction.rightScalarMultiple
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hfpoly : IsPolyhedralConvexFunction n f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsPolyhedralConvexFunction n (_root_.rightScalarMultiple f lam) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · exact polyhedralRightScalarMultipleZero hfpoly hproper
  · exact IsPolyhedralConvexFunction.of_polyhedral_epigraph
      (polyhedralAppendedEpigraphRightScalarMultipleOfPos hfpoly hproper hpos)

/-- The recession function of a proper polyhedral convex function is polyhedral. -/
theorem IsPolyhedralConvexFunction.recession
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hfpoly : IsPolyhedralConvexFunction n f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    IsPolyhedralConvexFunction n (recessionFunctionEReal f) := by
  apply IsPolyhedralConvexFunction.of_polyhedral_epigraph
  rw [← rayRecessionConeAppendedEpigraph hfpoly.1 hproper]
  exact hfpoly.2.recessionCone (hproper.2.1.image (prodLinearEquiv_append_coord n))

/-- For a proper polyhedral convex function, all nonnegative right scalar multiples
and the recession function are polyhedral. -/
theorem IsPolyhedralConvexFunction.rightScalarMultiple_and_recession
    (n : ℕ) (f : (Fin n → ℝ) → EReal)
    (hfpoly : IsPolyhedralConvexFunction n f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (∀ lam : ℝ, 0 ≤ lam → IsPolyhedralConvexFunction n (_root_.rightScalarMultiple f lam)) ∧
      IsPolyhedralConvexFunction n (recessionFunctionEReal f) :=
  ⟨fun _ hlam => hfpoly.rightScalarMultiple hproper hlam, hfpoly.recession hproper⟩
