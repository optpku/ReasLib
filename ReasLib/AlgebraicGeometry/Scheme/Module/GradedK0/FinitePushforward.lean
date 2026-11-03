/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FinitePushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedK0.Equivalence
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Functor

/-!
# Finite pushforward on filtered and graded Grothendieck groups

This file defines the homomorphisms induced by finite pushforward on filtered
and dimension-graded Grothendieck groups and their comparison with cycle pushforward.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.FinitePushforward

variable {S : Scheme.{u}} {X Y : Over S} (π : X ⟶ Y)
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsFinite π.left]
  (δ : S → ℤ) [UniversallyCatenary S] [IsDimensionFunction δ]

end AlgebraicGeometry.Scheme.Modules.FinitePushforward
