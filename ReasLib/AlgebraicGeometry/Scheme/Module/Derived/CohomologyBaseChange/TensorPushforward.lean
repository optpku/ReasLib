/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Tensor

/-!
# Base change for tensor products and derived pushforwards

This module defines the comparison from derived pullback to ordinary termwise pullback and
uses it to construct the tensor-pushforward base-change morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X' X S' S : Scheme.{u}}

variable (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)

end AlgebraicGeometry.Scheme.DerivedQCoh

end
