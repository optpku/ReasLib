/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Immersions of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is an immersion, closed immersion, or
open immersion when its transformation of functors of points is representable and all
represented pullbacks have the corresponding scheme morphism property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry

namespace AlgebraicSpace

/-- A morphism of algebraic spaces over `S` is an immersion if its transformation of functors
of points is representable and every represented pullback is an immersion of schemes. -/
class IsImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) : Prop where
  /-- The underlying transformation of functors of points has the relative immersion
  property. -/
  presheaf : (over (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf f

/-- A morphism of algebraic spaces over `S` is a closed immersion if its transformation of
functors of points is representable and every represented pullback is a closed immersion
of schemes. -/
class IsClosedImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) : Prop where
  /-- The underlying transformation of functors of points has the relative closed-immersion
  property. -/
  presheaf :
    (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf f

/-- A morphism of algebraic spaces over `S` is an open immersion if its transformation of
functors of points is representable and every represented pullback is an open immersion
of schemes. -/
class IsOpenImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) : Prop where
  /-- The underlying transformation of functors of points has the relative open-immersion
  property. -/
  presheaf : (over (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u})).presheaf f

end AlgebraicSpace

end AlgebraicGeometry


namespace AlgebraicGeometry

namespace AlgebraicSpace

namespace IsImmersion

end IsImmersion

namespace IsClosedImmersion

end IsClosedImmersion

namespace IsOpenImmersion

end IsOpenImmersion

end AlgebraicSpace

end AlgebraicGeometry
