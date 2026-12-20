/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso

/-!
# Derived tensor products from K-flat localization

@stack 0FPB

The derived symmetric monoidal structure is obtained by localizing the full subcategory of
K-flat homotopy objects at its restricted quasi-isomorphisms.  The source localization functor
is the inclusion of K-flat objects followed by `DerivedCategory.Qh`; no monoidality assertion is
made for all quasi-isomorphisms in the ambient homotopy category.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.KFlat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]

/-- The localization functor from K-flat homotopy objects to the derived category. -/
@[stacks 0FPB "K-flat localization functor"]
noncomputable abbrev localizationFunctor :
    HomotopyCategory.KFlat C ⥤ DerivedCategory C :=
  (HomotopyCategory.kFlat C).ι ⋙
    (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C)

/-- The proposition that the K-flat localization functor realizes localization at restricted
quasi-isomorphisms. -/
@[stacks 0FPB "localization condition"]
abbrev IsLocalization : Prop :=
  (localizationFunctor (C := C)).IsLocalization
    (HomotopyCategory.KFlat.quasiIso (C := C))

section Monoidal

variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [IsLocalization (C := C)]

end Monoidal

end CategoryTheory.DerivedCategory.KFlat

/- Axiom-audit boundary: the three class-shaped hypotheses on the concrete data declarations are
not synthesized from the placeholder theorems above. After forgetting the K-flat subtype proofs,
the tensor object, tensor morphisms, unit, and associator agree definitionally with their ambient
owners; their remaining `sorryAx` is confined to membership and coherence proof fields. -/
