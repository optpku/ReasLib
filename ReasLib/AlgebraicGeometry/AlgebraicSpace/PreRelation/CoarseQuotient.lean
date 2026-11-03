/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.CategoricalQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.OrbitSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme

/-!
# Coarse quotients of a pre-relation

A morphism of algebraic spaces over a base is a coarse quotient of a pre-relation when it
is both a categorical quotient and an orbit space. When the base is a scheme and the
objects are schemes, the same two conditions in the category of schemes yield a coarse
quotient in schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
