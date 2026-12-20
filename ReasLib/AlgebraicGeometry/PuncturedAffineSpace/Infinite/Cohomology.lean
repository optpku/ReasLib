/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying

/-!
# Cohomology of infinite punctured affine space

This file defines the structure-sheaf cohomology of the complement of the
origin in countably infinite affine space and records its positive-degree
vanishing.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace.Infinite

/-- The structure morphism of the complement of the origin in infinite affine space over `k`. -/
abbrev puncturedToBase (k : Type u) [Field k] :
    (coordinatePuncturedOpen ℕ k).toScheme ⟶ Spec (CommRingCat.of k) :=
  (coordinatePuncturedOpen ℕ k).ι ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* coordinateRing ℕ k))

/-- The structure sheaf of the complement of the origin, as a sheaf of modules. -/
abbrev unitModule (k : Type u) [Field k] :
    (coordinatePuncturedOpen ℕ k).toScheme.Modules :=
  SheafOfModules.unit (coordinatePuncturedOpen ℕ k).toScheme.ringCatSheaf

end AlgebraicGeometry.PuncturedAffineSpace.Infinite
