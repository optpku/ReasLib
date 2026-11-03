/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable

/-!
# Morphisms of presheaves representable by algebraic spaces

A morphism of presheaves on schemes over `S` is representable by algebraic spaces when
every base change along a Yoneda section from a scheme over `S` is an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (@representableByAlgebraicSpaces :
  ∀ {S : Scheme.{u}}, MorphismProperty ((Over S)ᵒᵖ ⥤ Type u))

end AlgebraicGeometry.AlgebraicSpace
