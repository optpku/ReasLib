/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.NatIso

/-!
# Global sections and stalks at geometric points

For sheaves of sets on the small étale site, global sections are evaluation
at the terminal object `X ⟶ X` and are right adjoint to the constant sheaf
functor. For the spectrum of an algebraically closed field, the identity
lift gives a canonical germ map from global sections to the identity stalk.

The module identifies the image of this identity point along a geometric
point's structure morphism with the original point and transports stalks
along that identification. It also defines the functor taking global
sections after inverse image along a geometric point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- Global sections on the small étale site are evaluation at the identity étale object. -/
def etaleSectionsFunctor (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (Type u) ⥤ Type u :=
  (sheafSections X.smallEtaleTopology (Type u)).obj
    (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance : X.Etale))

/-- Global sections send a sheaf morphism to its component at the identity étale object. -/
theorem etaleSectionsFunctor_map (X : Scheme.{u})
    {F G : Sheaf X.smallEtaleTopology (Type u)} (morphism : F ⟶ G) :
    (etaleSectionsFunctor X).map morphism =
      morphism.hom.app (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance : X.Etale)) := rfl

/-- The identity morphism is terminal in the small étale site. -/
def etaleIdentity_isTerminal (X : Scheme.{u}) :
    @IsTerminal X.Etale (inferInstance : Category.{u} X.Etale)
      (Scheme.Etale.mk (𝟙 X)) := by
  have terminal : IsTerminal ((Scheme.Etale.forget X).obj (Scheme.Etale.mk (𝟙 X))) := by
    rw [Scheme.Etale.forget_mk]
    exact Over.mkIdTerminal
  let forgetFullyFaithful := Scheme.Etale.forgetFullyFaithful X
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ forgetFullyFaithful.preimage (terminal.from ((Scheme.Etale.forget X).obj Y))) ?_
  intro Y f
  apply forgetFullyFaithful.map_injective
  exact terminal.hom_ext _ _

/-- The constant sheaf functor is left adjoint to global sections on the small étale site. -/
def etaleConstantSheafAdj (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    constantSheaf X.smallEtaleTopology (Type u) ⊣ etaleSectionsFunctor X :=
  constantSheafAdj X.smallEtaleTopology (Type u) (etaleIdentity_isTerminal X)

variable {S : Scheme.{u}}

/-- The stalk functor at a geometric point is the associated site-point sheaf fibre. -/
def stalkFunctor (s : GeometricPoint S) : Sheaf S.smallEtaleTopology (Type u) ⥤ Type u :=
  (GeometricPoint.toSmallEtalePoint s).sheafFiber

/-- The stalk functor evaluates to the site-point sheaf fibre. -/
theorem stalkFunctor_obj (s : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type u)) :
    (stalkFunctor s).obj F = (GeometricPoint.toSmallEtalePoint s).sheafFiber.obj F := rfl

/-- The stalk functor agrees with the presheaf fibre of the underlying presheaf. -/
theorem stalkFunctor_eq_presheafFiber (s : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type u)) :
    (stalkFunctor s).obj F = stalk s F.obj := rfl

/-- The source field of a geometric point gives an identity geometric point on its spectrum. -/
def idGeometricPoint (s : GeometricPoint S) : GeometricPoint (Spec (.of s.K)) :=
  @GeometricPoint.of (Spec (.of s.K)) s.K inferInstance s.isAlgClosed (𝟙 _)

/-- The identity lift defines the canonical germ from global sections to the identity stalk. -/
def identityStalkGerm (K : Type u) [Field K] [IsAlgClosed K] :
    etaleSectionsFunctor (Spec (.of K)) ⟶ stalkFunctor (GeometricPoint.of K (𝟙 _)) :=
  Functor.whiskerLeft (sheafToPresheaf (Spec (.of K)).smallEtaleTopology (Type u))
    ((GeometricPoint.toSmallEtalePoint (GeometricPoint.of K (𝟙 _))).toPresheafFiberNatTrans
      (MorphismProperty.Over.mk _ (𝟙 (Spec (.of K))) inferInstance)
      (Over.homMk (𝟙 (Spec (.of K))) (Category.comp_id _)))

/-- The image of the identity geometric point along its original morphism is the original point. -/
theorem imagePoint_idGeometricPoint (s : GeometricPoint S) :
    smallEtaleInverseImage_imagePoint s.hom (idGeometricPoint s) = s := by
  change (⟨FieldValuedPoint.of s.K (𝟙 _ ≫ s.hom), s.isAlgClosed⟩ : GeometricPoint S) = s
  rw [Category.id_comp]
  rfl

/-- Stalks at the image of the identity point are transported to stalks at the original point. -/
def stalkFunctor_imagePointIso (s : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type u)) :
    (GeometricPoint.toSmallEtalePoint
        (smallEtaleInverseImage_imagePoint s.hom (idGeometricPoint s))).sheafFiber.obj F ≅
      (stalkFunctor s).obj F :=
  eqToIso (congrArg (fun point ↦ (stalkFunctor point).obj F)
    (imagePoint_idGeometricPoint s))

variable (s : GeometricPoint S)
variable [HasWeakSheafify (Spec (.of s.K)).smallEtaleTopology (Type u)]
variable [∀ P : S.Etaleᵒᵖ ⥤ Type u, (smallEtalePullback s.hom).op.HasLeftKanExtension P]

/-- Inverse image along a geometric point followed by global sections on its source spectrum. -/
def pullbackThenSections : Sheaf S.smallEtaleTopology (Type u) ⥤ Type u :=
  (smallEtalePullback s.hom).sheafPullback (Type u)
      S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology ⋙
    etaleSectionsFunctor (Spec (.of s.K))

/-- Inverse image followed by sections evaluates the inverse-image sheaf at the identity object. -/
theorem pullbackThenSections_obj (F : Sheaf S.smallEtaleTopology (Type u)) :
    (pullbackThenSections s).obj F =
      (((smallEtalePullback s.hom).sheafPullback (Type u)
        S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology).obj F).obj.obj
          (op (MorphismProperty.Over.mk _ (𝟙 (Spec (.of s.K))) inferInstance :
            (Spec (.of s.K)).Etale)) := rfl

end AlgebraicGeometry.Scheme.Etale
