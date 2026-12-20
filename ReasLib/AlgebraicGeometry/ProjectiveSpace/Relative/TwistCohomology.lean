/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap

/-!
# Relative cohomology of twisting sheaves on projective space

This file defines the relative graded pieces and twisting sheaves on projective space over a
scheme, and describes their higher direct images under the structure morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The monomial exponent vectors of total degree `d` in `n + 1` variables.  This type is empty
when `d` is negative. -/
def relativeDegreeIndex (n : ℕ) (d : ℤ) : Type u :=
  ULift.{u, 0} { e : Fin (n + 1) → ℕ // 0 ≤ d ∧ ∑ i, e i = d.toNat }

end AlgebraicGeometry.ProjectiveSpace
