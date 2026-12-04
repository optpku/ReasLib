/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Derived Hom for modules

This module re-exports the canonical derived enriched Hom models for complexes of
modules over a commutative ring. It also exposes the AB5, AB4, and AB4* instances for
module categories and the Grothendieck abelian structure with the free rank-one
module as a separator.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace ModuleCat

end ModuleCat
