/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import stacks_project.Chap65.Definition_65_6_3_Hom

/-!
# Immersions of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is an immersion, closed immersion, or
open immersion when the corresponding transformation of functors of points is representable
and has the matching scheme morphism property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.IsImmersion :
  ∀ {S : Scheme.{u}} {F G : AlgebraicSpace S}, (F ⟶ G) → Prop)

#check (AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion :
  ∀ {S : Scheme.{u}} {F G : AlgebraicSpace S}, (F ⟶ G) → Prop)

#check (AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion :
  ∀ {S : Scheme.{u}} {F G : AlgebraicSpace S}, (F ⟶ G) → Prop)

end AlgebraicGeometry.AlgebraicSpace
