/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials

/-!
# Exterior powers and relative differentials of smooth morphisms

This module re-exports exterior powers of module sheaves, formed by sheafifying the
sectionwise exterior powers, and the relative differentials used to form differential
forms for smooth morphisms. It also re-exports the derived quasicoherent structure
sheaf module, where the structure sheaf is viewed in degree zero.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open DerivedCategory RingedSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SmoothOfRelativeDimension

end AlgebraicGeometry.SmoothOfRelativeDimension

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
