/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Comparison
public import ReasLib.CategoryTheory.Fibered.Groupoids.RelativeCech.Complex

/-!
# Functoriality of relative Čech complexes

A 2-commutative square induces a morphism
`e⁻¹ K^•(f, F) ⟶ K^•(g, e⁻¹ F)`; equivalences on the horizontal arrows
make it an isomorphism; 2-isomorphic 1-morphisms have isomorphic relative
Čech complexes.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Functor
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS wA

namespace CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech

open Cech

variable {C : Type u} [Category.{v} C]
variable {U X V Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

/-- Degree `n` comparison on `X` before taking the mate:
`f_{n,*} f_n⁻¹ F ⟶ e_* (g_{n,*} g_n⁻¹ (e⁻¹ F))`. -/
def map_f_toPushforward {f : U ⟶ X} {g : V ⟶ Y} {h : V ⟶ U} {e : Y ⟶ X}
    (t : h ≫ f ≅ g ≫ e) (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) (n : ℕ)
    [∀ G : (Simplex.Obj f ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor f ⦋n⦌).op G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor g ⦋n⦌).op G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (coveringMapFunctor t ⦋n⦌).op G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension ((coveringMapFunctor t ⦋n⦌).op ⋙ (apexFunctor f ⦋n⦌).op) G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor g ⦋n⦌ ⋙ toFunctor e).op G]
    [∀ G : Y.totalᵒᵖ ⥤ AddCommGrpCat.{wA}, HasRightKanExtension (toFunctor e).op G] :
    term f F ⦋n⦌ ⟶
      (toFunctor e).op.ran.obj (term g (Cech.inverseImage e F) ⦋n⦌) :=
  (presheafPullbackMap (A := AddCommGrpCat.{wA}) (coveringMapFunctor t ⦋n⦌) (apexFunctor f ⦋n⦌)
    (g := apexFunctor g ⦋n⦌ ⋙ toFunctor e)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro P Q a
      change (toFunctor e).map a.apex ≫ 𝟙 _ = 𝟙 _ ≫ (toFunctor e).map a.apex
      simp))).app
      ((apexFunctor f ⦋n⦌).op ⋙ F) ≫
    (presheafPushforwardCompIso (A := AddCommGrpCat.{wA}) (apexFunctor g ⦋n⦌) (toFunctor e)
      (Iso.refl _)).hom.app ((apexFunctor g ⦋n⦌).op ⋙ Cech.inverseImage e F)

/-- Degree `n` comparison `e⁻¹ (f_{n,*} f_n⁻¹ F) ⟶ g_{n,*} g_n⁻¹ (e⁻¹ F)`,
the `ranAdjunction` mate of `map_f_toPushforward`. -/
def map_f {f : U ⟶ X} {g : V ⟶ Y} {h : V ⟶ U} {e : Y ⟶ X} (t : h ≫ f ≅ g ≫ e)
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) (n : ℕ)
    [∀ G : (Simplex.Obj f ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor f ⦋n⦌).op G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor g ⦋n⦌).op G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (coveringMapFunctor t ⦋n⦌).op G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension ((coveringMapFunctor t ⦋n⦌).op ⋙ (apexFunctor f ⦋n⦌).op) G]
    [∀ G : (Simplex.Obj g ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor g ⦋n⦌ ⋙ toFunctor e).op G]
    [∀ G : Y.totalᵒᵖ ⥤ AddCommGrpCat.{wA}, HasRightKanExtension (toFunctor e).op G] :
    (presheafInverseImage (toFunctor e) AddCommGrpCat.{wA}).obj (term f F ⦋n⦌) ⟶
      term g (Cech.inverseImage e F) ⦋n⦌ :=
  (((toFunctor e).op.ranAdjunction AddCommGrpCat.{wA}).homEquiv
      (term f F ⦋n⦌) (term g (Cech.inverseImage e F) ⦋n⦌)).symm
    (map_f_toPushforward t F n)

/-- The canonical pullback between relative terms induced by a two-isomorphism. -/
def twoIsoMap_f {f f' : U ⟶ X} (t : f ≅ f') (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) (n : ℕ)
    [∀ G : (Simplex.Obj f ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor f ⦋n⦌).op G]
    [∀ G : (Simplex.Obj f' ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (apexFunctor f' ⦋n⦌).op G]
    [∀ G : (Simplex.Obj f' ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension (twoIsoReindex t ⦋n⦌).op G]
    [∀ G : (Simplex.Obj f' ⦋n⦌)ᵒᵖ ⥤ AddCommGrpCat.{wA},
      HasRightKanExtension ((twoIsoReindex t ⦋n⦌).op ⋙ (apexFunctor f ⦋n⦌).op) G] :
    term f F ⦋n⦌ ⟶ term f' F ⦋n⦌ :=
  (presheafPullbackMap (A := AddCommGrpCat.{wA}) (twoIsoReindex t ⦋n⦌) (apexFunctor f ⦋n⦌)
    (g := apexFunctor f' ⦋n⦌)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro P Q a
      change a.apex ≫ 𝟙 _ = 𝟙 _ ≫ a.apex
      simp))).app
      ((apexFunctor f ⦋n⦌).op ⋙ F)

end CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech
