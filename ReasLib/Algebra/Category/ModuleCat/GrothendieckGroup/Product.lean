/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Product.Finite
public import ReasLib.Algebra.Category.ModuleCat.Product.FiniteProjective
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property.Functor
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Grothendieck Groups of Product Rings

Modules over a product ring split into their two idempotent factors.  This file presents the
resulting maps on the projective and finite-module Grothendieck groups.  The low-level factor
construction and its finite/projective closures live in the neutral `ModuleCat.Product` layers;
this file keeps only the Grothendieck-group maps and equivalences in the separate `Projective` and
`Finite` namespaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.ModuleCat.K0.Product

namespace Projective

variable (R : Type u) (S : Type v) [Ring R] [Ring S]

/-- The pair of projective Grothendieck classes obtained from the two idempotent factors. -/
@[stacks 00JH "projective K0 factor classes"]
def factorClass (M : ModuleCat.FiniteProjective.{max u v, w} (R × S)) :
    projective.{u, w} R × projective.{v, w} S :=
  ( projectiveOf.{u, w} R (ModuleCat.Product.FiniteProjective.left R S M)
  , projectiveOf.{v, w} S (ModuleCat.Product.FiniteProjective.right R S M) )

end Projective

namespace Finite

variable (R : Type u) (S : Type v) [Ring R] [Ring S]

/-- The pair of finite-module Grothendieck classes obtained from the two idempotent factors. -/
@[stacks 00JH "finite K0 factor classes"]
def factorClass (M : FGModuleCat.{w} (R × S)) : finite.{u, w} R × finite.{v, w} S :=
  ( finiteOf.{u, w} R (ModuleCat.Product.Finite.left R S M)
  , finiteOf.{v, w} S (ModuleCat.Product.Finite.right R S M) )

end Finite

variable (R : Type u) (S : Type v) [Ring R] [Ring S]

end CategoryTheory.ModuleCat.K0.Product

end
