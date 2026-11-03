/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Groupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.Over

/-!
# Base change from morphisms over an algebraic space into primed stacks

A finite-type morphism `X ⟶ T` determines a based functor `S_T ⥤ᵇ Spaces'_ft`
by sending a scheme-point of `T` to the base change `X_U ⟶ U`. Packing this
assignment on the groupoid of finite-type morphisms over `T` yields the
comparison functor to based functors. The fp-flat-proper variant is analogous.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces CategoryTheory.Limits
open Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

namespace FtOver

/-- A pullback square remains strongly cartesian when the objects of `Spaces`
are restricted to any full subcategory. -/
private theorem cartesian_of_pullback {S : Scheme.{u}}
    {P : ObjectProperty (Spaces S)} {A B : P.FullSubcategory} (φ : A ⟶ B)
    (h : IsPullback φ.hom.left A.obj.hom B.obj.hom ((ofOverFunctor S).map φ.hom.right)) :
    Functor.IsStronglyCartesian.property (P.ι ⋙ Spaces.p) φ := by
  refine { universal_property' := ?_ }
  intro R g ψ hψ
  have hbase := IsHomLift.eq_of_isHomLift (P.ι ⋙ Spaces.p)
    (g ≫ (P.ι ⋙ Spaces.p).map φ) ψ
  change g ≫ φ.hom.right = ψ.hom.right at hbase
  have hw : ψ.hom.left ≫ B.obj.hom =
      (R.obj.hom ≫ (ofOverFunctor S).map g) ≫ (ofOverFunctor S).map φ.hom.right := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hbase]
    exact ψ.hom.w
  let χ : R ⟶ A :=
    { hom :=
        { left := h.lift ψ.hom.left (R.obj.hom ≫ (ofOverFunctor S).map g) hw
          right := g
          w := h.lift_snd _ _ _ } }
  refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
  · exact IsHomLift.map (P.ι ⋙ Spaces.p) χ
  · apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · exact h.lift_fst _ _ _
    · exact hbase
  · rintro τ ⟨hτlift, hτcomp⟩
    have ht : τ.hom.right = g :=
      (IsHomLift.eq_of_isHomLift (P.ι ⋙ Spaces.p) g τ).symm
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply h.hom_ext
      · change τ.hom.left ≫ φ.hom.left =
          h.lift ψ.hom.left (R.obj.hom ≫ (ofOverFunctor S).map g) hw ≫ φ.hom.left
        rw [h.lift_fst]
        exact congrArg (fun ζ : R ⟶ B ↦ ζ.hom.left) hτcomp
      · change τ.hom.left ≫ A.obj.hom =
          h.lift ψ.hom.left (R.obj.hom ≫ (ofOverFunctor S).map g) hw ≫ A.obj.hom
        rw [h.lift_snd]
        simpa only [ht, CategoryTheory.Functor.id_map] using τ.hom.w
    · exact ht

end FtOver

namespace FpFlatProperOver

end FpFlatProperOver

end AlgebraicGeometry.AlgebraicSpace.Spaces
