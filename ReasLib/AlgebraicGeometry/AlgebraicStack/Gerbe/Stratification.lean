/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.SetTheory.Cardinal.Order
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.LocallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia

/-!
# Well-ordered stratifications by gerbes

Successive closed remainders support reduced locally closed gerbe strata.
Dense maximal strata determine a canonical stratification up to order isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids (toFunctor)

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.GerbeStratification

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

section Remainders

variable {I : Type (u + 1)} [LinearOrder I]

end Remainders

end AlgebraicGeometry.AlgebraicStack.GerbeStratification
