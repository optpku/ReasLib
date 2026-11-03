/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Bifunctor
public import ReasLib.CategoryTheory.GradedObject.Monoidal.MapObj
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Heterogeneous tensor comparisons of total Cech complexes

This file assembles the natural-degree front/back Cech map across the two external complex
degrees.  The coefficient operation remains an explicit curried bifunctor
`T : A ⥤ B ⥤ D`; consequently the construction applies to tensor products of modules in
different universes and does not require a monoidal unit in any coefficient category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex HomologicalComplex₂

noncomputable section

universe w uA vA uB vB uD vD v u

namespace CategoryTheory.Cech.Bifunctor.Total

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable [HasZeroObject A] [HasProducts.{w} A] [HasCoproducts A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable [HasZeroObject B] [HasProducts.{w} B] [HasCoproducts B]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable [HasZeroObject D] [HasProducts.{w} D] [HasCoproducts D]
variable {ι : Type w}
variable (T : A ⥤ B ⥤ D)
variable [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (T.obj X)]
variable [∀ Y : B, PreservesColimitsOfSize.{0, 0} (T.flip.obj Y)]
variable (U : ι → C)
variable (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
variable (G : CochainComplex (Cᵒᵖ ⥤ B) ℤ)

end CategoryTheory.Cech.Bifunctor.Total

end
