/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration.Small
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration

/-!
# Grothendieck category tools for quasi-coherent modules

This module re-exports cardinal-bounded generation for quasi-coherent
subobjects and the smallness machinery for cardinal-generated module sheaves.
It also makes available the existence of enough injectives in Grothendieck
categories, adjoint functor theorems, and tools for fully faithful adjoints.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
