/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation

/-!
# Characterizations of étale morphisms of algebraic stacks

A morphism of algebraic stacks is étale if and only if it is DM and every
étale morphism from an algebraic space into a 2-fibre product against an
arbitrary algebraic-space test remains étale after composing to that test
space, equivalently if and only if some fppf algebraic-space cover of the
target admits a surjective étale algebraic-space atlas whose composite is
étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Etale

namespace forallAlgebraicSpace

end forallAlgebraicSpace

namespace existsFppfSquare

end existsFppfSquare

end AlgebraicGeometry.AlgebraicStack.Etale
