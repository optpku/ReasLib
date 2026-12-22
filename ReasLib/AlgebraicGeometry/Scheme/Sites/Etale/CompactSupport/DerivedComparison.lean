/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Grp.ULiftIntModule
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Comparison of compactly supported global sections and derived cohomology

The canonical comparison factors through global sections of extension by zero
on a compactification, coefficient conversion, and degree-zero derived cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section CoefficientSheaf

variable {Y : Scheme.{u}}
variable [Y.smallEtaleTopology.HasSheafCompose AddCommGrpCat.toULiftIntModule]

/-- The sheaf of `ULift ℤ`-modules associated to an abelian small-étale sheaf. -/
def etaleAbelianToIntModuleSheaf
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)) :=
  (sheafCompose Y.smallEtaleTopology AddCommGrpCat.toULiftIntModule).obj F

end CoefficientSheaf

variable {k : Type u} [Field k]
variable {X : SchemeOverField k}
variable [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [IsOpenImmersion (Compactification.Of.ι P)]
variable [IsProper P.obj.right.hom]

variable [HasSheafify X.left.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : X.left.Etale,
  HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasSheafify P.obj.right.left.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : P.obj.right.left.Etale,
  HasWeakSheafify (P.obj.right.left.smallEtaleTopology.over U)
    (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory
  (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasSheafify (Spec (CommRingCat.of k)).smallEtaleTopology
  (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : (Spec (CommRingCat.of k)).Etale,
  HasWeakSheafify ((Spec (CommRingCat.of k)).smallEtaleTopology.over U)
    (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory
  (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ),
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]

variable [((smallEtalePullback P.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} (ULift.{u} ℤ)) (Spec (CommRingCat.of k)).smallEtaleTopology
    P.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback P.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} (ULift.{u} ℤ)) (Spec (CommRingCat.of k)).smallEtaleTopology
      P.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))
    (ComplexShape.up ℤ))]
variable [HasDerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))]
variable [((sheafSections (Spec (CommRingCat.of k)).smallEtaleTopology
    (ModuleCat.{u} (ULift.{u} ℤ))).obj
    (op (globalEtale (Spec (CommRingCat.of k))))).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((sheafSections (Spec (CommRingCat.of k)).smallEtaleTopology
        (ModuleCat.{u} (ULift.{u} ℤ))).obj
      (op (globalEtale (Spec (CommRingCat.of k))))))
  (HomologicalComplex.quasiIso
    (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))
    (ComplexShape.up ℤ))]
variable [CompactSpace (Spec (CommRingCat.of k))]
variable [QuasiSeparatedSpace (Spec (CommRingCat.of k))]
variable [HasWeakSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify P.obj.right.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]
variable [∀ G : P.obj.right.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback (Compactification.Of.ι P)).op.HasLeftKanExtension G]
variable [((smallEtalePullback (Compactification.Of.ι P)).sheafPushforwardContinuous
    AddCommGrpCat.{u} P.obj.right.left.smallEtaleTopology
    X.left.smallEtaleTopology).IsRightAdjoint]
variable [X.left.smallEtaleTopology.HasSheafCompose AddCommGrpCat.toULiftIntModule]
variable [P.obj.right.left.smallEtaleTopology.HasSheafCompose AddCommGrpCat.toULiftIntModule]
variable [X.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})]
variable [P.obj.right.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Etale

end
