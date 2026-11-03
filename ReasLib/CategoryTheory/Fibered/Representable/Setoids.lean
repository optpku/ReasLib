/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
-- Import decisions:
-- * `RepresentedBy` is public because `Functor.IsRepresentable` occurs in the criterion.
-- * `Representable` is public because it owns
--   `FiberedCategoryOver.Groupoids.IsRepresentable`.
-- * `Fibered.FiberIsoClassPresheaf.Basic` is public because it owns the canonical
--   `Functor.fiberIsoClassPresheaf`.
-- * `Fibered.InSetoids` is public because the criterion exposes
--   `Functor.IsFibered.InSetoids`.
public import Mathlib.CategoryTheory.RepresentedBy
public import ReasLib.CategoryTheory.Fibered.InSetoids
public import ReasLib.CategoryTheory.Fibered.Representable.Lifted
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic

/-!
# Representability through fiberwise isomorphism classes

The representability criterion for a category fibred in groupoids is expressed using the
canonical set-valued presheaf of fiberwise isomorphism classes.  Fine-grained projections and a
constructor keep applications from repeatedly unpacking the conjunction in the criterion.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Functor

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

end FiberedCategoryOver.Groupoids

end CategoryTheory
