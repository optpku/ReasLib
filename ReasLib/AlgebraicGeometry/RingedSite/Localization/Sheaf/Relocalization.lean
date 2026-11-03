/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements.Relocalization
public import ReasLib.CategoryTheory.Sites.Localization.Representable.Relocalization
public import ReasLib.CategoryTheory.Sites.Topos.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relocalization at a map of sheaves

A map `s : G ⟶ F` induces a functor between the two category-of-elements
sites.  This module packages its ring-valued direct image and structure map as
a morphism of ringed topoi.  It also owns the canonical invertible triangle
with the two localization morphisms to the ambient ringed topos.

The slice-topos pullback comparison remains as a low-level view; it is not the
owner of the relocalization morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf.Localization

noncomputable section

universe u v

namespace RingedSite.Localization.AtSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section CategoryOfElements

variable (O : Sheaf J RingCat.{max u v})
variable {G F : Sheaf J (Type v)} (s : G ⟶ F)

section DirectImage

variable [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ RingCat.{max u v},
  (relocalizationFunctor s).op.HasPointwiseRightKanExtension P]

section ToposMorphism

variable [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type (max u v),
  (relocalizationFunctor s).op.HasPointwiseRightKanExtension P]

section Triangle

variable [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ RingCat.{max u v},
  (localizationProjection F).op.HasPointwiseRightKanExtension P]
variable [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ RingCat.{max u v},
  (localizationProjection G).op.HasPointwiseRightKanExtension P]
variable [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type (max u v),
  (localizationProjection F).op.HasPointwiseRightKanExtension P]
variable [∀ P : G.obj.Elementsᵒᵖᵒᵖ ⥤ Type (max u v),
  (localizationProjection G).op.HasPointwiseRightKanExtension P]

end Triangle

end ToposMorphism

end DirectImage

end CategoryOfElements

section SliceTopos

variable [J.HasSheafCompose (forget RingCat.{max u v})]

end SliceTopos

end RingedSite.Localization.AtSheaf

namespace CategoryTheory.GrothendieckTopology.RepresentableLocalization

end CategoryTheory.GrothendieckTopology.RepresentableLocalization
