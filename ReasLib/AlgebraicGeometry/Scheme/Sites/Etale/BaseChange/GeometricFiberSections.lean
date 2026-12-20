/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GeometricPointSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback

/-!
# Restriction of étale sections to a geometric fiber

A lift of a geometric point of the base to an étale neighborhood induces a map from the
geometric fiber of a scheme morphism to the pullback of that neighborhood. Pulling back
along the projection from the geometric fiber gives a map of étale objects from the
identity object of the fiber.

For a set-valued sheaf on the source, the adjunction unit and this map of étale objects
restrict a section of the direct image on the pointed neighborhood to a global section
of the inverse-image sheaf on the geometric fiber.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (s : GeometricPoint S)
variable [HasWeakSheafify X.smallEtaleTopology (Type u)]
variable [HasWeakSheafify S.smallEtaleTopology (Type u)]
variable [HasWeakSheafify (pullback f s.hom).smallEtaleTopology (Type u)]
variable [∀ P : X.Etaleᵒᵖ ⥤ Type u,
  (smallEtalePullback (pullback.fst f s.hom)).op.HasLeftKanExtension P]

/-- A lift of a geometric point to an étale object induces a morphism from the
geometric fibre to the base change of that étale object. -/
def geometricFiberToBaseChange {U : S.Etale}
    (x : (GeometricPoint.toSmallEtalePoint s).fiber.obj U) :
    pullback f s.hom ⟶ ((smallEtalePullback f).obj U).left :=
  pullback.lift (pullback.snd f s.hom ≫ x.left) (pullback.fst f s.hom) (by
    calc
      (pullback.snd f s.hom ≫ x.left) ≫ U.hom =
          pullback.snd f s.hom ≫ (x.left ≫ U.hom) := Category.assoc _ _ _
      _ = pullback.snd f s.hom ≫ s.hom :=
        congrArg (fun lift ↦ pullback.snd f s.hom ≫ lift) (Over.w x)
      _ = pullback.fst f s.hom ≫ f := pullback.condition.symm)

/-- A pointed étale neighbourhood induces a morphism from the identity étale
object of the geometric fibre to the pullback of that neighbourhood. -/
def geometricFiberIdentityToBaseChange {U : S.Etale}
    (x : (GeometricPoint.toSmallEtalePoint s).fiber.obj U) :
    Scheme.Etale.mk (𝟙 (pullback f s.hom)) ⟶
      (smallEtalePullback (pullback.fst f s.hom)).obj ((smallEtalePullback f).obj U) := by
  refine (Scheme.Etale.forgetFullyFaithful (pullback f s.hom)).preimage ?_
  refine CategoryTheory.Over.homMk
    (pullback.lift (geometricFiberToBaseChange f s x) (𝟙 (pullback f s.hom)) (by
      change geometricFiberToBaseChange f s x ≫ pullback.snd U.hom f =
        𝟙 (pullback f s.hom) ≫ pullback.fst f s.hom
      exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)) ?_
  exact pullback.lift_snd _ _ _

/-- A direct-image section on a pointed étale neighbourhood restricts to a
global section of the inverse-image sheaf on the geometric fibre. -/
def etalePushforwardSectionToGeometricFiberSections
    (F : Sheaf X.smallEtaleTopology (Type u)) (U : S.Etale)
    (x : (GeometricPoint.toSmallEtalePoint s).fiber.obj U)
    (t : ((CategoryTheory.sheafToPresheaf S.smallEtaleTopology (Type u)).obj
        ((Scheme.smallEtaleDirectImage.{u, u} f).obj F)).obj (op U)) :
    etaleGlobalSections
      ((Sheaf.smallEtaleInverseImage (pullback.fst f s.hom) (Type u)).obj F) :=
  ((Sheaf.smallEtaleInverseImage (pullback.fst f s.hom) (Type u)).obj F).obj.map
    (op (geometricFiberIdentityToBaseChange f s x))
    (((smallEtalePullback (pullback.fst f s.hom)).sheafPushforwardContinuousObjObjIso
        (Type u) ((Sheaf.smallEtaleInverseImage (pullback.fst f s.hom) (Type u)).obj F)
        ((smallEtalePullback f).obj U)).hom
      ((((smallEtalePullback (pullback.fst f s.hom)).sheafAdjunctionContinuous
            (Type u) X.smallEtaleTopology
            (pullback f s.hom).smallEtaleTopology).unit.app F).hom.app
        (op ((smallEtalePullback f).obj U)) t))

end AlgebraicGeometry.Scheme.Hom

end
