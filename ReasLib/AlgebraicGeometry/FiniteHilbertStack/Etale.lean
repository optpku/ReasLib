/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Square
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic

/-!
# Étale morphisms of finite Hilbert stacks

For positive degree, a 2-commutative square whose horizontal morphisms are
representable by algebraic spaces and étale induces a representable étale
morphism of finite Hilbert stacks. It is surjective when the bottom morphism
and the canonical comparison to the two-fibre product are surjective.
The identity-base specializations are also provided.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FiniteHilbertStack
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

variable {S : Scheme.{u}}

end AlgebraicGeometry.Groupoids.Hom
