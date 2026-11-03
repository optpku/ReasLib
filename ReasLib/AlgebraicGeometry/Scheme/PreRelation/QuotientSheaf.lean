/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientPresheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification

/-!
# Quotient sheaves of scheme pre-relations

This module sheafifies the objectwise quotient presheaf of a scheme pre-relation and records
its canonical quotient map and comparison with the kernel pair.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- The quotient sheaf of a scheme pre-relation for a Grothendieck topology on schemes over the
base. Its values are raised one universe before sheafification. -/
noncomputable def quotientSheaf {S : Scheme.{u}} {U : Over S}
    (J : GrothendieckTopology (Over S)) (P : PreRelation U) :
    Sheaf J (Type (u + 1)) :=
  (presheafToSheaf J (Type (u + 1))).obj
    (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})

/-- The underlying presheaf of `quotientSheaf` is the sheafification of the universe-raised
quotient presheaf. -/
theorem quotientSheaf_val {S : Scheme.{u}} {U : Over S}
    (J : GrothendieckTopology (Over S)) (P : PreRelation U) :
    (P.quotientSheaf J).obj =
      sheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) := by
  rfl

/-- The section of the quotient sheaf represented by a morphism `a : T ⟶ U`. -/
noncomputable def quotientClass {S : Scheme.{u}} {U T : Over S}
    (J : GrothendieckTopology (Over S)) (P : PreRelation U) (a : T ⟶ U) :
    (P.quotientSheaf J).obj.obj (op T) :=
  (toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).app (op T)
    (ULift.up (Quot.mk (P.pointRel T) a))

/-- The quotient class of a point is obtained from the unit of sheafification applied to its
objectwise quotient class. -/
theorem quotientClass_def {S : Scheme.{u}} {U T : Over S}
    (J : GrothendieckTopology (Over S)) (P : PreRelation U) (a : T ⟶ U) :
    P.quotientClass J a =
      (toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).app (op T)
        (ULift.up (Quot.mk (P.pointRel T) a)) := by
  rfl

/-- The canonical morphism from the universe-raised representable sheaf of `U` to the quotient
sheaf of `P`. -/
noncomputable def quotientMap {S : Scheme.{u}} {U : Over S}
    (J : GrothendieckTopology (Over S)) [J.Subcanonical] (P : PreRelation U) :
    J.uliftYoneda.{u + 1}.obj U ⟶ P.quotientSheaf J :=
  J.uliftYonedaEquiv.symm (P.quotientClass J (𝟙 U))

/-- Evaluation of the quotient map sends a represented point to its quotient class. -/
theorem quotientMap_app {S : Scheme.{u}} {U T : Over S}
    (J : GrothendieckTopology (Over S)) [J.Subcanonical]
    (P : PreRelation U) (a : T ⟶ U) :
    (P.quotientMap J).hom.app (op T) (ULift.up a) = P.quotientClass J a := by
  have hrepr :
      (P.quotientMap J).hom.app (op T) (ULift.up a) =
        (P.quotientSheaf J).obj.map a.op (P.quotientClass J (𝟙 U)) := by
    simpa [quotientMap] using
      (J.uliftYonedaEquiv_symm_app_apply
        (x := P.quotientClass J (𝟙 U)) (Y := op T) (f := a))
  rw [hrepr, quotientClass_def]
  have hnat :
      (P.quotientSheaf J).obj.map a.op
        ((CategoryTheory.toSheafify J
          (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app (op U)
          (ULift.up (Quot.mk (P.pointRel U) (𝟙 U)))) =
        (CategoryTheory.toSheafify J
          (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app (op T)
          (((P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map a.op)
            (ULift.up (Quot.mk (P.pointRel U) (𝟙 U)))) := by
    change (CategoryTheory.sheafify J
        (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).map a.op
        ((CategoryTheory.toSheafify J
          (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app (op U)
          (ULift.up (Quot.mk (P.pointRel U) (𝟙 U)))) =
      (CategoryTheory.toSheafify J
        (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app (op T)
        (((P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map a.op)
          (ULift.up (Quot.mk (P.pointRel U) (𝟙 U))))
    have hnat := congrArg (fun k => k (ULift.up (Quot.mk (P.pointRel U) (𝟙 U))))
      (((CategoryTheory.toSheafify J
        (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).naturality a.op).symm)
    simpa [Category.assoc] using hnat
  rw [hnat]
  have hmap :
      ((P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map a.op)
        (ULift.up (Quot.mk (P.pointRel U) (𝟙 U))) =
      ULift.up (Quot.mk (P.pointRel T) a) := by
    change ULift.up (P.quotientPresheaf.map a.op (Quot.mk (P.pointRel U) (𝟙 U))) = _
    rw [P.quotientPresheaf_map_mk]
    rfl
  exact congrArg
    ((CategoryTheory.toSheafify J
      (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app (op T))
    hmap

/-- The sheafification unit commutes with restriction of quotient-presheaf sections. -/
private lemma quotientSheafMap_apply_toSheafify {S : Scheme.{u}} {U T T' : Over S}
    (J : GrothendieckTopology (Over S)) (P : PreRelation U) (f : T' ⟶ T)
    (x : (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).obj (op T)) :
    (P.quotientSheaf J).1.map f.op
      ((CategoryTheory.toSheafify J (P.quotientPresheaf ⋙
        CategoryTheory.uliftFunctor.{u + 1, u})).app (op T) x) =
      (CategoryTheory.toSheafify J (P.quotientPresheaf ⋙
        CategoryTheory.uliftFunctor.{u + 1, u})).app (op T')
        (((P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map f.op) x) := by
  change (CategoryTheory.sheafify J (P.quotientPresheaf ⋙
      CategoryTheory.uliftFunctor.{u + 1, u})).map f.op
      ((CategoryTheory.toSheafify J (P.quotientPresheaf ⋙
        CategoryTheory.uliftFunctor.{u + 1, u})).app (op T) x) =
    (CategoryTheory.toSheafify J (P.quotientPresheaf ⋙
      CategoryTheory.uliftFunctor.{u + 1, u})).app (op T')
      (((P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map f.op) x)
  have hnat := congrArg (fun k => k x)
    (((CategoryTheory.toSheafify J (P.quotientPresheaf ⋙
      CategoryTheory.uliftFunctor.{u + 1, u})).naturality f.op).symm)
  simpa [Category.assoc] using hnat

/-- Restricting a quotient class along a morphism gives the quotient class of the restricted
point. -/
theorem quotientClass_map {S : Scheme.{u}} {U T T' : Over S}
    (J : GrothendieckTopology (Over S)) (P : PreRelation U) (f : T' ⟶ T) (a : T ⟶ U) :
    (P.quotientSheaf J).1.map f.op (P.quotientClass J a) = P.quotientClass J (f ≫ a) := by
  rw [quotientClass_def, quotientClass_def]
  rw [quotientSheafMap_apply_toSheafify J P f]
  have hmap :
      ((P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map f.op)
          (ULift.up (Quot.mk (P.pointRel T) a)) =
        ULift.up (Quot.mk (P.pointRel T') (f ≫ a)) := by
    change ULift.up (P.quotientPresheaf.map f.op (Quot.mk (P.pointRel T) a)) = _
    rw [P.quotientPresheaf_map_mk]
    rfl
  exact congrArg
    ((CategoryTheory.toSheafify J (P.quotientPresheaf ⋙
      CategoryTheory.uliftFunctor.{u + 1, u})).app (op T'))
    hmap

end AlgebraicGeometry.Scheme.PreRelation
