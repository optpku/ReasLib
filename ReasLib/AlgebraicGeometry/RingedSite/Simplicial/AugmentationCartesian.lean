/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.AugmentationTopos
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Cartesian

/-! # Cartesian module pullbacks along ringed simplicial augmentations -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsMorphismDiagram.{u, v, max u v} C J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type (max u v))]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type (max u v)),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : D ⥤ C.obj ⦋0⦌)
variable [HasWeakSheafify K.toGrothendieck (Type (max u v))]

variable [∀ P : Dᵒᵖ ⥤ Type (max u v), u0.op.HasLeftKanExtension P]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ Type (max u v)),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck (Type (max u v)))]
variable [IsAugmentation.{u, v, max u v} C J K u0]

variable (O_D : Sheaf K.toGrothendieck RingCat.{max u v})

variable [K.toGrothendieck.HasSheafCompose (forget RingCat.{max u v})]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{max u v})]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type (max u v))]

end CategoryTheory.SimplicialSites
