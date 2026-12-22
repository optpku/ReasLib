/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteKernel
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.Algebra.Module.Graded.LowerBound
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import ReasLib.Algebra.Module.Graded.Left.Category
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import ReasLib.RingTheory.Polynomial.Numerical
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.Biproduct
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Hilbert polynomial data for triples of plane quadrics

`threeQuadricHilbertValues` lists the integer-valued Hilbert polynomials
for the plane, a conic, a line with a point, a line, and the constant values
zero through four. `threeQuadricWitness` gives an explicit triple of
polynomials over any field for each entry in the list. Each polynomial in
each triple is homogeneous of degree two, with zero allowed.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The nine numerical polynomials for cokernels of three plane quadrics,
ordered as the plane, conic, line with a point, line, and lengths zero to four.
The plane formula is integer-valued on all integers; its division is in ℤ, not in the field. -/
def threeQuadricHilbertValues (j : Fin 9) (n : ℤ) : ℤ :=
  ![(n + 2) * (n + 1) / 2, 2 * n + 1, n + 2, n + 1, 0, 1, 2, 3, 4] j

/-- Explicit triples over every field realizing the nine listed values in order.
The length-one triple is nonmonomial and works also in characteristic two. -/
def threeQuadricWitness (k : Type u) [Field k] (j : Fin 9) :
    Fin 3 → MvPolynomial (Fin 3) k :=
  let x : MvPolynomial (Fin 3) k := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) k := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) k := MvPolynomial.X 2
  ![![0, 0, 0], ![x ^ 2, 0, 0], ![x ^ 2, x * y, 0], ![x ^ 2, x * y, x * z],
    ![x ^ 2, y ^ 2, z ^ 2], ![x * z + y ^ 2, y * z + x ^ 2, x * y],
    ![x ^ 2, y ^ 2, x * z], ![x ^ 2, x * y, y ^ 2], ![x ^ 2, y ^ 2, 0]] j

/-- Every entry of each explicit witness has homogeneous degree two, including zero. -/
theorem threeQuadricWitness_homogeneous (k : Type u) [Field k] (j : Fin 9) :
    ∀ i, threeQuadricWitness k j i ∈ grading k 2 2 := by
  intro i
  fin_cases j <;> fin_cases i <;> simp only [threeQuadricWitness]
  all_goals change MvPolynomial.IsHomogeneous _ 2
  all_goals first
    | exact MvPolynomial.isHomogeneous_zero (Fin 3) k 2
    | exact MvPolynomial.isHomogeneous_X_pow _ 2
    | exact (MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _)
    | exact ((MvPolynomial.isHomogeneous_X k _).mul (MvPolynomial.isHomogeneous_X k _)).add
        (MvPolynomial.isHomogeneous_X_pow _ 2)

end AlgebraicGeometry.ProjectiveSpace
