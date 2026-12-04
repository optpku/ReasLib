/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections

/-!
# Scalar actions on scheme cohomology

This module re-exports the global-sections approach to scheme cohomology,
including the canonical action of the ring of global functions. A morphism
`X ⟶ Spec R` gives an `R`-module structure by restriction of scalars along
the induced map from `R` to the ring of global functions on `X`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
