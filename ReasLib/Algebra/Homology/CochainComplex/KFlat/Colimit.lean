/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.TermwiseFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Colimit
public import ReasLib.CategoryTheory.Monoidal.Flat.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of K-flat cochain complexes

@stack 06YR

K-flatness is preserved by a colimit when that colimit is exact and tensoring on the left
preserves it.  Existence of the total tensor product is expressed by the canonical graded-object
owner, independently of how its coproducts are constructed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v uI vI

namespace CochainComplex.IsKFlat

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

end

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I] [IsFiltered I]
variable [HasFilteredColimitsOfSize.{vI, uI} C] [AB5OfSize.{vI, uI} C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

end

end CochainComplex.IsKFlat

namespace HomologicalComplex.IsTermwiseFlat

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]

end

end HomologicalComplex.IsTermwiseFlat

namespace HomologicalComplex.KFlat.termwiseFlat

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I] [IsFiltered I]
variable [HasFilteredColimitsOfSize.{vI, uI} C] [AB5OfSize.{vI, uI} C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

end

end HomologicalComplex.KFlat.termwiseFlat
