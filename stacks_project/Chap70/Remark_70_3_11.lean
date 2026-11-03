/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LimitPreservation.ToBase
import StacksCheckRecall

/-!
# Locally of finite presentation of an algebraic space over its base

An algebraic space `X` over a scheme `S` is locally of finite presentation over
`S` if and only if its functor of points preserves directed affine limits.
Surjectivity of the comparison `colim X(T_i) ⟶ X(T)` on directed inverse limits
of affine schemes over `S` already implies that property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 70.3.11 (1): Let `S` be a scheme. Let `X` be an algebraic space over
`S`. Then `X` is locally of finite presentation over `S` if and only if `X`, as
a functor `(Over S)ᵒᵖ ⥤ Type`, is limit preserving. Compare with Limits,
Remark 32.6.2. -/

/- Remark 70.3.11 (2): In the criterion of Remark 70.3.11 (1), it suffices that
the comparison `colim X(T_i) ⟶ X(T)` is surjective whenever `T = lim T_i` is a
directed inverse limit of affine schemes over `S`. -/

end AlgebraicGeometry.AlgebraicSpace
