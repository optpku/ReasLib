/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded

/-!
# Derived pullback and boundedness

This module reexports derived pullback on complexes with quasicoherent
cohomology and exact pullback along open immersions. It also provides the
inclusions of the bounded-below, bounded-above, and bounded cohomology
subcategories into the unbounded category, together with limits for
subcategories defined by morphism properties.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.Flat

end AlgebraicGeometry.Scheme.DerivedQCoh.Flat
