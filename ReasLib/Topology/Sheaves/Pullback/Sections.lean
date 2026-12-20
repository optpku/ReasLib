/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import ReasLib.Topology.Sheaves.Pullback.Composition

/-!
# Sections of pullback sheaves

This file packages the rule sending an arrow `f : Y ⟶ X` to the sections of `f⁻¹ G` over the
inverse image of a fixed open of `X`.  The construction is functorial on an over category and is
independent of any site topology or inverse-limit hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u v w

namespace TopCat.Sheaf.PullbackSections

variable {C : Type (w + 1)} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]

/-- The canonical map on sections induced by pulling back first along `g` and then along `f`. -/
noncomputable def iteratedMap {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : Z.Sheaf C) (U : Opens Z) :
    ((((g⁻¹).obj G).presheaf).obj (op ((Opens.map g).obj U))) ⟶
      ((((f ≫ g)⁻¹).obj G).presheaf).obj (op ((Opens.map (f ≫ g)).obj U)) :=
  (((pullbackPushforwardAdjunction C f).unit.app ((g⁻¹).obj G)).1.app
      (op ((Opens.map g).obj U))) ≫
    ((pullbackComp (A := C) f g).hom.app G).1.app
      (op ((Opens.map f).obj ((Opens.map g).obj U))) ≫
    eqToHom (congrArg
      (fun V : Opens X ↦ ((((f ≫ g)⁻¹).obj G).presheaf).obj (op V))
      (Opens.map_comp_obj f g U).symm)

/-- The transition map on pullback sections along a morphism in an over category. -/
noncomputable def overMap {I : Type u} [Category.{v} I] (F : I ⥤ TopCat.{w}) {i : I}
    (G : (F.obj i).Sheaf C) (U : Opens (F.obj i)) {A B : Over i} (φ : A ⟶ B) :
    ((((F.map B.hom)⁻¹).obj G).presheaf).obj
        (op ((Opens.map (F.map B.hom)).obj U)) ⟶
      ((((F.map A.hom)⁻¹).obj G).presheaf).obj
        (op ((Opens.map (F.map A.hom)).obj U)) :=
  iteratedMap (F.map φ.left) (F.map B.hom) G U ≫
    eqToHom (congrArg
      (fun k : F.obj A.left ⟶ F.obj i ↦
        ((((k⁻¹).obj G).presheaf).obj (op ((Opens.map k).obj U))))
      ((F.map_comp φ.left B.hom).symm.trans
        (congrArg (fun k ↦ F.map k) (Over.w φ))))

end TopCat.Sheaf.PullbackSections
