/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtSource.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.RingTheory.Unramified.Locality

/-!
# Locality of unramified scheme morphisms

This file relates unramifiedness and G-unramifiedness to local properties of
the induced ring homomorphisms and records affine, cover, and restriction
criteria, including locality on the source for the étale precoverage.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Unramified

end AlgebraicGeometry.Unramified

namespace AlgebraicGeometry.GUnramified

end AlgebraicGeometry.GUnramified
