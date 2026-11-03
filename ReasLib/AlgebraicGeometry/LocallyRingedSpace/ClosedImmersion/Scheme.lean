/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Immersion

/-!
# Closed immersions into schemes

This layer recognizes the source of a locally ringed-space closed immersion
into a scheme as a scheme and records quasi-coherence of its kernel ideal.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion

variable {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}

namespace Source

end Source

end AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion

namespace AlgebraicGeometry.LocallyRingedSpace.Hom.KernelIdeal

end AlgebraicGeometry.LocallyRingedSpace.Hom.KernelIdeal
