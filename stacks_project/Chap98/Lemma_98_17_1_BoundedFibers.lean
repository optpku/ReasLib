/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.BoundedFiniteTypeFibers

/-!
# Bounded finite-type field fibres

The uniform bound on isomorphism classes and arrows in finite-type field fibres.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver
open scoped Cardinal

universe u

#check (AlgebraicGeometry.GroupoidsOver.HasBoundedFiniteTypeFibers :
  ∀ {S : Scheme.{u}} (X : GroupoidsOver S), Prop)

