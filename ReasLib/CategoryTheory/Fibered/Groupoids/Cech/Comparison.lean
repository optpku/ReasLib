/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
public import ReasLib.CategoryTheory.Fibered.Groupoids.Cech.Complex

/-!
# Functoriality of Čech complexes of categories fibred in groupoids

A 2-commutative square induces a morphism of Čech complexes; equivalences on the
horizontal arrows make it an isomorphism; 2-isomorphic 1-morphisms have isomorphic
Čech complexes.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Functor
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS wA

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Cech

variable {C : Type u} [Category.{v} C]
variable {U X V Y : FiberedCategoryOver.Groupoids C}

/-- Inverse image of an abelian presheaf along a 1-morphism of categories fibred in
groupoids. -/
abbrev inverseImage (e : Y ⟶ X) (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA}) :
    Y.totalᵒᵖ ⥤ AddCommGrpCat.{wA} :=
  (presheafInverseImage (toFunctor e) AddCommGrpCat.{wA}).obj F

/-- The total-category functor `V_n ⥤ U_n` induced by a 2-commutative square. -/
def coveringMapFunctor {f : U ⟶ X} {g : V ⟶ Y} {h : V ⟶ U} {e : Y ⟶ X}
    (t : h ≫ f ≅ g ≫ e) (n : SimplexCategory) :
    Simplex.Obj g n ⥤ Simplex.Obj f n := by
  refine {
    obj P :=
      Simplex.objMk (fun i ↦ (toFunctor h).obj (P.vertices i)) ((toFunctor e).obj P.apex)
        (fun i ↦ (toFunctorIso t).app (P.vertices i) ≪≫ (toFunctor e).mapIso (P.iso i))
    map ψ :=
      Simplex.homMk (fun i ↦ (toFunctor h).map (ψ.vertex i)) ((toFunctor e).map ψ.apex) ?_
    map_id := ?_
    map_comp := ?_
  }
  · rename_i P Q
    intro i
    change (toFunctor f).map ((toFunctor h).map (ψ.vertex i)) ≫
        ((toFunctorIso t).hom.app _ ≫ (toFunctor e).map (Q.iso i).hom) =
      ((toFunctorIso t).hom.app _ ≫ (toFunctor e).map (P.iso i).hom) ≫
        (toFunctor e).map ψ.apex
    have ht := (toFunctorIso t).hom.naturality (ψ.vertex i)
    change (toFunctor f).map ((toFunctor h).map (ψ.vertex i)) ≫
        (toFunctorIso t).hom.app _ =
      (toFunctorIso t).hom.app _ ≫ (toFunctor e).map ((toFunctor g).map (ψ.vertex i)) at ht
    calc
      _ = ((toFunctorIso t).hom.app _ ≫
          (toFunctor e).map ((toFunctor g).map (ψ.vertex i))) ≫
            (toFunctor e).map (Q.iso i).hom :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun k ↦ k ≫ (toFunctor e).map (Q.iso i).hom) ht)
      _ = (toFunctorIso t).hom.app _ ≫
          (toFunctor e).map ((toFunctor g).map (ψ.vertex i) ≫ (Q.iso i).hom) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun k ↦ (toFunctorIso t).hom.app _ ≫ k)
            ((toFunctor e).map_comp _ _).symm)
      _ = (toFunctorIso t).hom.app _ ≫
          (toFunctor e).map ((P.iso i).hom ≫ ψ.apex) :=
        congrArg (fun k ↦ (toFunctorIso t).hom.app _ ≫ (toFunctor e).map k) (ψ.comm i)
      _ = _ :=
        (congrArg (fun k ↦ (toFunctorIso t).hom.app _ ≫ k)
          ((toFunctor e).map_comp _ _)).trans (Category.assoc _ _ _).symm
  · intro P
    apply Limits.CategoricalPullback.hom_ext
    · funext i
      exact (toFunctor h).map_id _
    · exact (toFunctor e).map_id _
  · intro P Q R ψ χ
    apply Limits.CategoricalPullback.hom_ext
    · funext i
      exact (toFunctor h).map_comp _ _
    · exact (toFunctor e).map_comp _ _

/-- Reindexing of covering simplices along a 2-isomorphism of 1-morphisms. -/
def twoIsoReindex {f f' : U ⟶ X} (t : f ≅ f') (n : SimplexCategory) :
    Simplex.Obj f' n ⥤ Simplex.Obj f n := by
  refine {
    obj P :=
      Simplex.objMk P.vertices P.apex
        (fun i ↦ (toFunctorIso t).app (P.vertices i) ≪≫ P.iso i)
    map ψ := Simplex.homMk ψ.vertex ψ.apex ?_
    map_id := ?_
    map_comp := ?_
  }
  · rename_i P Q
    intro i
    change (toFunctor f).map (ψ.vertex i) ≫
        ((toFunctorIso t).hom.app _ ≫ (Q.iso i).hom) =
      ((toFunctorIso t).hom.app _ ≫ (P.iso i).hom) ≫ ψ.apex
    rw [← Category.assoc, (toFunctorIso t).hom.naturality, Category.assoc,
      ψ.comm i, ← Category.assoc]
  · intro P
    rfl
  · intro P Q R ψ χ
    rfl

/-- Pullback along a 2-isomorphism and its inverse acts identically on sections. -/
theorem twoIsoReindex_sections_cancel {f f' : U ⟶ X} (t : f ≅ f')
    (n : SimplexCategory) (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{wA})
    (s : globalSections ((apexFunctor f n).op ⋙ F)) (P : Simplex.Obj f n) :
    s.val (Opposite.op ((twoIsoReindex t n).obj ((twoIsoReindex t.symm n).obj P))) =
      s.val (Opposite.op P) := by
  let ψ : (twoIsoReindex t n).obj ((twoIsoReindex t.symm n).obj P) ⟶ P :=
    Simplex.homMk (fun _ ↦ 𝟙 _) (𝟙 _) (by
      intro i
      change (toFunctor f).map (𝟙 _) ≫ (P.iso i).hom =
        ((toFunctorIso t).hom.app _ ≫
          ((toFunctorIso t).inv.app _ ≫ (P.iso i).hom)) ≫ 𝟙 _
      simp only [Functor.map_id, Category.id_comp, Category.comp_id,
        Iso.hom_inv_id_app_assoc])
  have hs := s.property ψ.op
  change (F.map (𝟙 P.apex).op) (s.val (Opposite.op P)) = _ at hs
  simp only [op_id, Functor.map_id, ConcreteCategory.id_apply] at hs
  exact hs.symm

end CategoryTheory.FiberedCategoryOver.Groupoids.Cech
