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
# Neighbourhood étale-local properties of morphisms of algebraic spaces

A scheme-morphism property holds near a point of an algebraic-space morphism
when its étale-local lift holds after restriction to an open neighbourhood.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Scheme.Germ.MorphismProperty

namespace etaleLocalNear

end etaleLocalNear

end AlgebraicGeometry.AlgebraicSpace
