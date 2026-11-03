/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Simplicial.AugmentationSpectralSequence
public import ReasLib.CategoryTheory.Sites.Grothendieck.AugmentationSpectralSequence
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck

/-!
# Augmentation spectral sequences

The augmentation spectral sequence has first page `R^q a_{p,*} K_p`, the canonical
Čech differential, and abutment `R^{p+q} a_* K`, functorially in `K`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape DerivedCategory Opposite
open FilteredComplex.SpectralSequence.Realization
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : D ⥤ C.obj ⦋0⦌)
variable [HasWeakSheafify K.toGrothendieck (Type (max u v))]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type (max u v))]

variable [∀ P : Dᵒᵖ ⥤ Type (max u v), u0.op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type (max u v)),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [h_morphism : IsMorphismDiagram C J]
variable [h_aug : IsAugmentation C J K u0]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ Type (max u v)),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{max u v}]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ AddCommGrpCat.{max u v}),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{max u v}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

variable [HasSheafify K.toGrothendieck AddCommGrpCat.{max u v}]

variable [HasEqualizers (Sheaf K.toGrothendieck AddCommGrpCat.{max u v})]

/- Lemma 85.9.3 (1): Existence of the augmentation spectral sequence
for morphism diagrams of sites. -/

/- Lemma 85.9.3 (2): Functoriality of the augmentation spectral sequence
for morphism diagrams of sites. -/

end CategoryTheory.SimplicialSites

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : F.obj (op ⦋0⦌) ⥤ D)
variable [IsFiberwiseSite F J]
variable [IsAugmentation F J K u0]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{max u v}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{max u v}]
variable [HasSheafify (topology F J) AddCommGrpCat.{max u v}]
variable [HasSheafify K.toGrothendieck AddCommGrpCat.{max u v}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{max u v},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (n : SimplexCategory) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{max u v}),
    (IsAugmentation.stageFunctor F u0 n).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{max u v}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck AddCommGrpCat.{max u v})]

/- Lemma 85.9.3 (3): Existence of the augmentation spectral sequence
for fiberwise simplicial sites. -/

/- Lemma 85.9.3 (4): Functoriality of the augmentation spectral sequence
for fiberwise simplicial sites. -/

end CategoryTheory.Grothendieck
