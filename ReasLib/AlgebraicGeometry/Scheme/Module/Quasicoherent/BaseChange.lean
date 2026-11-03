/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Adjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flat base change for quasi-coherent modules

This module defines the base-change transformation between restricted
quasi-coherent pullback and pushforward functors and records its invertibility
for a cartesian square with flat base morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh.BaseChange

end AlgebraicGeometry.Scheme.QCoh.BaseChange
