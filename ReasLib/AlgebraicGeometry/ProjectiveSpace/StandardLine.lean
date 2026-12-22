/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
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
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import ReasLib.RingTheory.GradedAlgebra.Quotient

/-!
# The standard coordinate line in projective space

The closed subscheme `V₊(X_2, …, X_n) ⊂ ProjectiveSpace.scheme k n` for `1 ≤ n`,
realized as `Proj` of the corresponding homogeneous quotient, together with the
pushforward of the restriction of a twisting sheaf along that line.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.StandardLine

/-- The homogeneous coordinates `X_i` for `2 ≤ i` cutting out the standard
coordinate line in `ProjectiveSpace.scheme k n`. When `n = 1` this set is empty. -/
def generators (k : Type u) [Field k] (n : ℕ) :
    Set (MvPolynomial (Fin (n + 1)) k) :=
  Set.image (coordinate n : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)
    {i : Fin (n + 1) | 2 ≤ (i : ℕ)}

end AlgebraicGeometry.ProjectiveSpace.StandardLine
