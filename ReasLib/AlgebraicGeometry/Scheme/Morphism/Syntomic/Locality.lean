/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic

/-!
# Affine-local syntomicity

This module re-exports syntomicity for scheme morphisms, expressed by syntomic
maps on coordinate rings of compatible affine neighbourhoods. The exports also
include the complete intersection condition on the closed fibre local ring
and the local complete intersection property for schemes over a field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry.Scheme.Hom
