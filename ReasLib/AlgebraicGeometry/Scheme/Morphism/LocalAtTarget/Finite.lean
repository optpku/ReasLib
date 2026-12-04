/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.LocallyOfFiniteType

/-!
# Finite morphisms and affine target covers

This module reexports the affine-cover criterion for finite morphisms. The inverse
images of the affine opens in the cover must be affine, and their coordinate rings
must be finite modules over the corresponding target coordinate rings. It also
reexports the characterization of finite morphisms as integral morphisms locally
of finite type.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsFinite

end AlgebraicGeometry.IsFinite
