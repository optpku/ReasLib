/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Forward
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Reverse
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism

/-!
# Explicit equivalence of categorical-pullback fibers

The forward strictification and choice-free reverse embedding assemble into an
equivalence on each fiber.  This module owns the unit, counit, triangle, and
equivalence API for a specified cleavage on the right leg.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Limits.CategoricalPullback

end CategoryTheory

/- Data audit: the counit and inverse-unit components are assembled from the explicit
`Fiber.forward.cartesianIso` and `CategoricalPullback.mkIso`. Deferred axioms occur only in
verticality, compatibility, naturality, and triangle proofs; no inverse is obtained from an
`IsIso` proof. -/
