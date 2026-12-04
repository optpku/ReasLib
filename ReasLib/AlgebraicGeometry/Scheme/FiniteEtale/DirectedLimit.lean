/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale

/-!
# Finite étale covers and categorical constructions for directed systems

This module re-exports the category of finite étale covers and its pullback
functors. It also exposes the Grothendieck construction for bicategorical
diagrams, locally discrete bicategories, and localization of categories.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped CategoryTheory.Bicategory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
