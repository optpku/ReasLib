/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Ext of rational points of projective space

Global Ext groups of the structure sheaf of a closed rational point of projective
space are finite-dimensional, with dimensions given by binomial coefficients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The closed `k`-rational point `(1 : 0 : … : 0)` of `scheme k n`, obtained as the
origin of the standard `T_0`-chart. -/
noncomputable def standardRationalPoint (k : Type u) [Field k] (n : ℕ) :
    Spec (CommRingCat.of k) ⟶ scheme k n :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k)))
      (fun _ : ULift.{u} (Fin n) ↦ 0) ≫
    (CoordinateChart.iso n 0).inv ≫ (coordinateBasicOpen n 0).1.ι

end AlgebraicGeometry.ProjectiveSpace
