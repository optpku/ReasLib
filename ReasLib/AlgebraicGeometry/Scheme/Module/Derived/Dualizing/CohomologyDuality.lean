/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.DualizingModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.DualizingModule.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingModule

/-!
# Dualizing modules and scheme cohomology

This module gathers the dualizing-module and exceptional inverse-image
interfaces used for cohomological duality of proper morphisms. It re-exports
the construction of the dualizing module from the cohomology of a normalized
dualizing complex in degree minus the Krull dimension, together with the
module structure on scheme cohomology over the ring of global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.ExceptionalInverseImage

end AlgebraicGeometry.Scheme.ExceptionalInverseImage
