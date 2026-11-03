/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Finite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.SupportDimension.Serre
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Finite pushforward of coherent modules

This file defines finite pushforward on coherent modules and on the relative
support-dimension filtration.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.FinitePushforward

section Coherent

variable {S : Scheme.{u}} {X Y : Over S} (π : X ⟶ Y)
  [IsLocallyNoetherian S] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
  [IsFinite π.left]

end Coherent

section Filtered

variable {S : Scheme.{u}} {X Y : Over S} (π : X ⟶ Y)
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsFinite π.left]
variable (δ : S → ℤ) [UniversallyCatenary S] [IsDimensionFunction δ]

end Filtered

end AlgebraicGeometry.Scheme.Modules.FinitePushforward
