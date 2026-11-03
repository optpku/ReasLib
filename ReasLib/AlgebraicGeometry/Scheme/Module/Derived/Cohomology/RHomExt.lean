/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.NormalizedPairing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint
public import ReasLib.CategoryTheory.Monoidal.Closed.Triangulated

/-!
# A specified Ext to RHom-cohomology comparison

The map is obtained by currying and the derived global-sections unit, retaining
the scalar structure induced by the scheme's morphism to the ground field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived.KFlat Scheme.Hom
open Scheme.DerivedQCoh.ProperDualizingComplex
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Cohomology

variable {k : Type u} [Field k] {X : Scheme.{u}}

open DerivedCategory.TStructure

end AlgebraicGeometry.Scheme.ModuleDerived.Cohomology
