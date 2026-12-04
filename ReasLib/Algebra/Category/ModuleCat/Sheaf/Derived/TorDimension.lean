/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative

/-!
# Imports for Tor dimension of sheaves of modules

This module re-exports slice sites and the passage from exact functors to
derived categories. It also provides the tensor product of module sheaves
induced by monoidal sheafification and the predicate that a derived object
admits a termwise flat cochain representative supported in a given interval.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w r

namespace CategoryTheory.Sheaf.ModuleDerived

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [CommRing Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]

variable [Abelian (Sheaf J (ModuleCat.{w} Λ))]
variable [∀ U : C, Abelian (Sheaf (J.over U) (ModuleCat.{w} Λ))]
variable [HasDerivedCategory.{r} (Sheaf J (ModuleCat.{w} Λ))]
variable [∀ U : C, HasDerivedCategory.{r} (Sheaf (J.over U) (ModuleCat.{w} Λ))]

variable [∀ U : C, ((J.over U).W (A := ModuleCat.{w} Λ)).IsMonoidal]

end CategoryTheory.Sheaf.ModuleDerived
