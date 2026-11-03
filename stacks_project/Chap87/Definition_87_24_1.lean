/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/- Definition 87.24.1 (1): a morphism `f : Y ⟶ X` of formal algebraic spaces over a
scheme `S` is locally of finite type if it is representable by algebraic spaces
and is locally of finite type in the sense of Bootstrap, Definition 80.4.1, i.e.
the Bootstrap transfer `relativeAlgebraicSpaces (@AlgebraicSpace.LocallyOfFiniteType S)`. -/

/- Definition 87.24.1 (2): a morphism `f : Y ⟶ X` of formal algebraic spaces over a
scheme `S` is of finite type if it is locally of finite type and quasi-compact
in the sense of Definition 87.17.4, i.e. the induced map of algebraic-space
reductions `mapReduction f` is a quasi-compact morphism of algebraic spaces. -/

/- The identity morphism of a formal algebraic space is of finite type. -/

/- A morphism of formal algebraic spaces is of finite type when it is locally
of finite type and the induced map of algebraic-space reductions is
quasi-compact. -/

end AlgebraicGeometry.FormalAlgebraicSpace
