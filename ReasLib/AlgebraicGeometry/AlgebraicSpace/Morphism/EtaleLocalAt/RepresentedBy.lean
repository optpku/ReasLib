/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.RepresentedBy

/-!
# Étale-local morphism properties and immersions of algebraic spaces

This module re-exports the tests for morphism properties on étale scheme squares,
including tests on the induced morphisms of scheme germs through a chosen point.
It also brings together immersions of algebraic spaces and the scheme-germ
interface for representing étale-local properties.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Scheme.Germ.MorphismProperty

end AlgebraicGeometry.AlgebraicSpace
