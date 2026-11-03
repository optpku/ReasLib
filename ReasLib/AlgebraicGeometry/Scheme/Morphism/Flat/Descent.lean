/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Descent
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Descent of flatness for scheme morphisms

This file records descent of flatness along flat surjective morphisms of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X Y : Scheme.{u}} (h : X ⟶ Y) (f : Y ⟶ S)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Flat

end AlgebraicGeometry.Flat
