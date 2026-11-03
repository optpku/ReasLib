/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Single
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Epi

/-!
# Cohomology of epimorphic inverse systems of derived quasicoherent modules

Degreewise epimorphic transitions identify the cohomology of a derived inverse limit with the
ordinary inverse limit of the cohomology sheaves.  The latter is again a homotopy limit and is
acyclic on affine opens in positive degrees.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.DerivedQCoh

end
