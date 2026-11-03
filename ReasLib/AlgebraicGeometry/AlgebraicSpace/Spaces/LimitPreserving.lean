/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Groupoids
public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects

/-!
# Limit preservation for finite-presentation, flat, proper algebraic spaces

Over directed inverse limits of affine schemes, finite-presentation, flat, proper
algebraic spaces descend up to isomorphism, and their fibre Hom-types are colimits
of the canonical stage Hom-diagrams in `Type (u + 1)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits
open CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open AlgebraicGeometry.AlgebraicSpace.Spaces
open AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects
open TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids

variable (S : Scheme.{u})

end AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids
