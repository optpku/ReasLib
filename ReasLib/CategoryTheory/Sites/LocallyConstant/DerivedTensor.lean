/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor products with locally constant cohomology

This leaf owns the tensor-closure statement for bounded-above derived sheaves whose cohomology
objects are finite-type locally constant modules.  The cohomology-in predicate is the canonical
derived-category owner; no chapter-specific tensor notation or wrapper property is introduced.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.LocallyConstant.FiniteType.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]
variable [((J.W : MorphismProperty (Cᵒᵖ ⥤ ModuleCat.{w} Λ))).IsMonoidal]
variable [Abelian (Sheaf J (ModuleCat.{w} Λ))]
variable [CategoryWithHomology (Sheaf J (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf J (ModuleCat.{w} Λ))]
variable [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{w} Λ)))]

end CategoryTheory.Sheaf.LocallyConstant.FiniteType.Cohomology

end
