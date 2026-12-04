/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.LocalCompleteIntersection

/-!
# Syntomic and local complete intersection morphisms

This module re-exports flatness and syntomicity for morphisms of algebraic spaces,
both tested on commutative squares with étale vertical arrows from schemes. It
also re-exports the modules on local complete intersections for algebraic spaces
and on the relation between syntomic and local complete intersection morphisms
of schemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Syntomic

end AlgebraicGeometry.AlgebraicSpace.Syntomic

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
