/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.BivariantClass.Rationalization
public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point
public import ReasLib.LinearAlgebra.BilinearMap

/-!
# Products and pullbacks for Chow correspondences

For schemes `X`, `Y`, and `Z` over a field, the space used to compose
correspondences is the pullback of `X × Y` and `Y × Z` over `Y`. This module
constructs its projection to `X × Z` and proves that the defining square stays
cartesian on underlying schemes. It also gives properness and finite-type
facts for product projections, pullback comparisons involving the field point,
and the degree identity for the action on homological Chow groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- The field point is locally of finite type over itself. -/
instance point_locallyOfFiniteType (k : Type u) [Field k] :
    LocallyOfFiniteType (⊤_ (SchemeOverField k)).hom := by
  let e : (⊤_ (SchemeOverField k)) ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal
  have h : e.hom.left = (⊤_ (SchemeOverField k)).hom := by
    simpa only [Category.comp_id] using! e.hom.w
  haveI : IsIso e.hom.left := by
    change IsIso ((Over.forget _).map e.hom)
    infer_instance
  rw [← h]
  haveI : IsOpenImmersion e.hom.left := IsOpenImmersion.of_isIso e.hom.left
  exact locallyOfFiniteType_of_isOpenImmersion e.hom.left

/-- The first product projection is proper when the second factor is proper over the field. -/
instance productFst_isProper (X Y : SchemeOverField k) [IsProper Y.hom] :
    IsProper (Limits.prod.fst : X ⨯ Y ⟶ X).left := by
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) Limits.prod.snd)
      (prodIsProd X Y)).flip ‹IsProper Y.hom›

/-- The second product projection is proper when the first factor is proper over the field. -/
instance productSnd_isProper (X Y : SchemeOverField k) [IsProper X.hom] :
    IsProper (Limits.prod.snd : X ⨯ Y ⟶ Y).left := by
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) Limits.prod.snd)
      (prodIsProd X Y)) ‹IsProper X.hom›

/-- The product projections over a field form a pullback square against maps to its point. -/
theorem pointProductIsPullback (X : SchemeOverField k) {Y : SchemeOverField k}
    (g : Y ⟶ SchemeOverField.point k) :
    IsPullback (Limits.prod.fst : X ⨯ Y ⟶ X).left
      (Limits.prod.snd : X ⨯ Y ⟶ Y).left (terminal.from X).left g.left := by
  have hg : g = terminal.from Y := terminal.hom_ext _ _
  subst g
  exact (IsPullback.of_hasBinaryProduct' X Y).map (Over.forget _)

/-- The canonical pullback comparison with `X ⨯ Y` respects the structure maps. -/
theorem pointProductIso_hom_base
    (X : SchemeOverField k) {X' Y : SchemeOverField k}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ SchemeOverField.point k)
    (square : IsPullback i.left f'.left (terminal.from X).left g.left) :
    (square.isoIsPullback X.left Y.left (pointProductIsPullback X g)).hom ≫
        (X ⨯ Y).hom = X'.hom := by
  rw [← (Limits.prod.fst : X ⨯ Y ⟶ X).w, ← Category.assoc,
    square.isoIsPullback_hom_fst]
  exact i.w

/-- The canonical isomorphism from a cartesian representative over the point to a product. -/
noncomputable def pointProductIso
    (X : SchemeOverField k) {X' Y : SchemeOverField k}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ SchemeOverField.point k)
    (square : IsPullback i.left f'.left (terminal.from X).left g.left) :
    X' ≅ X ⨯ Y :=
  Over.isoMk (square.isoIsPullback X.left Y.left (pointProductIsPullback X g))
    (pointProductIso_hom_base X i f' g square)

/-- The point-product comparison followed by the first projection is the given map. -/
theorem pointProductIso_hom_fst
    (X : SchemeOverField k) {X' Y : SchemeOverField k}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ SchemeOverField.point k)
    (square : IsPullback i.left f'.left (terminal.from X).left g.left) :
    (pointProductIso X i f' g square).hom ≫ Limits.prod.fst = i := by
  apply Over.OverMorphism.ext
  exact square.isoIsPullback_hom_fst _ _ (pointProductIsPullback X g)

section PointComparison

end PointComparison

/-- The cartesian space on which two composable correspondences are intersected. -/
abbrev CompositionSpace (X Y Z : SchemeOverField k) : SchemeOverField k :=
  pullback (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.fst : Y ⨯ Z ⟶ Y)

/-- The underlying square defining the correspondence-composition space is cartesian. -/
theorem composition_isPullback (X Y Z : SchemeOverField k) :
    IsPullback
      (pullback.fst (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y)).left
      (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y)).left
      (Limits.prod.snd : X ⨯ Y ⟶ Y).left
      (Limits.prod.fst : Y ⨯ Z ⟶ Y).left := by
  exact (IsPullback.of_hasPullback (Limits.prod.snd : X ⨯ Y ⟶ Y)
    (Limits.prod.fst : Y ⨯ Z ⟶ Y)).map (Over.forget _)

/-- The first projection from a product is locally of finite type when its
second factor is locally of finite type over the field. -/
instance productFst_locallyOfFiniteType (Y Z : SchemeOverField k)
    [LocallyOfFiniteType Z.hom] :
    LocallyOfFiniteType (Limits.prod.fst : Y ⨯ Z ⟶ Y).left := by
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (Limits.prod.fst : Y ⨯ Z ⟶ Y) Limits.prod.snd)
      (prodIsProd Y Z)).flip ‹LocallyOfFiniteType Z.hom›

/-- Projection from the correspondence-composition space to `X ⨯ Z`. -/
def compositionProjection (X Y Z : SchemeOverField k) :
    CompositionSpace X Y Z ⟶ X ⨯ Z :=
  Limits.prod.lift
    (pullback.fst (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫
      (Limits.prod.fst : X ⨯ Y ⟶ X))
    (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫
      (Limits.prod.snd : Y ⨯ Z ⟶ Z))

/-- The projection to `Z` through `X ⨯ Z` agrees with the projection through
`Y ⨯ Z`. -/
theorem compositionProjection_snd (X Y Z : SchemeOverField k) :
    compositionProjection X Y Z ≫ (Limits.prod.snd : X ⨯ Z ⟶ Z) =
      pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫ (Limits.prod.snd : Y ⨯ Z ⟶ Z) := by
  exact Limits.prod.lift_snd _ _

section IntegralComposition

end IntegralComposition

section RationalConstructions

/-- The product projection followed by the structure map is the projection to the point. -/
theorem productFst_comp_toPoint (X : SchemeOverField k) :
    (Limits.prod.fst : X ⨯ SchemeOverField.point k ⟶ X) ≫ terminal.from X =
      (Limits.prod.snd : X ⨯ SchemeOverField.point k ⟶ SchemeOverField.point k) := by
  exact terminal.hom_ext _ _

/-- Pulling the identity of `X` back along the second projection from
`Spec k × X` gives the cartesian square presenting that projection. -/
theorem pointProductSndIsPullback (X : SchemeOverField k) :
    IsPullback
      (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X).left
      (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X).left
      (𝟙 X : X ⟶ X).left
      (𝟙 X : X ⟶ X).left := by
  haveI : IsIso (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X).left := by
    change IsIso ((Over.forget _).map (Limits.prod.leftUnitor X).hom)
    infer_instance
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- Pulling the identity of `X` back along the first projection from `X × Y`
gives the cartesian square presenting that projection. -/
theorem productFstIdentityIsPullback (X Y : SchemeOverField k) :
    IsPullback
      (Limits.prod.fst : X ⨯ Y ⟶ X).left
      (𝟙 (X ⨯ Y) : X ⨯ Y ⟶ X ⨯ Y).left
      (𝟙 X : X ⟶ X).left
      (Limits.prod.fst : X ⨯ Y ⟶ X).left := by
  exact IsPullback.of_id_snd

/-- The grading identity for the action of a degree-`r` correspondence on
homological degree `-s`. -/
theorem pullbackDegree (r s : ℤ) : -s - r = -(r + s) := by
  simp [sub_eq_add_neg, add_comm]

end RationalConstructions

end AlgebraicGeometry.Correspondence
