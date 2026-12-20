/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction

/-!
# Extension by zero along étale morphisms of algebraic spaces

An étale morphism `f : U ⟶ X` of algebraic spaces induces extension by zero
`f_!` as the sheaf pullback of étale restriction, left adjoint to `f⁻¹`. The
trace `Tr_f : f_! ℤ̲ ⟶ ℤ̲` is the adjunct of the canonical identification
`ℤ̲_U ≅ f⁻¹ ℤ̲_X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace EtaleRestriction

variable {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
  (V : smallEtaleSite X)

end EtaleRestriction

/-- Abelian sheaves on the small étale site of an algebraic space admit sheafification
in the coefficient universe of the site's morphisms. -/
instance smallEtaleTopology_hasSheafify_addCommGrpCat (X : AlgebraicSpace S) :
    HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1} := by
  infer_instance

/-- Commutative-ring-valued sheaves on the small étale site of an algebraic space
admit weak sheafification in the successor coefficient universe. -/
instance smallEtaleTopology_hasWeakSheafify_commRingCat_succ (X : AlgebraicSpace S) :
    HasWeakSheafify (smallEtaleTopology X) CommRingCat.{u + 1} := by
  infer_instance

/-- Ring-valued sheaves on the small étale site of an algebraic space admit weak
sheafification. -/
instance smallEtaleTopology_hasWeakSheafify_ringCat (X : AlgebraicSpace S) :
    HasWeakSheafify (smallEtaleTopology X) RingCat.{u + 1} := by
  infer_instance

/-- Coefficient change from commutative rings to rings preserves sheaves on the small
étale topology of an algebraic space. -/
instance smallEtaleTopology_hasSheafCompose_commRingCat (X : AlgebraicSpace S) :
    (smallEtaleTopology X).HasSheafCompose
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) := by
  infer_instance

/-- Coefficient change from rings to abelian groups preserves sheaves on the small
étale topology of an algebraic space. -/
instance smallEtaleTopology_hasSheafCompose_ringCat (X : AlgebraicSpace S) :
    (smallEtaleTopology X).HasSheafCompose
      (forget₂ RingCat.{u + 1} AddCommGrpCat.{u + 1}) := by
  infer_instance

/-- On the small étale topology of an algebraic space, sheafification equivalences of
abelian sheaves in the morphism universe are the locally bijective morphisms. -/
instance smallEtaleTopology_wEqualsLocallyBijective_addCommGrpCat
    (X : AlgebraicSpace S) :
    (smallEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by
  infer_instance

/-- The canonical sheaf-valued extension-by-zero functor along an étale morphism of
algebraic spaces, constructed by left Kan extension followed by sheafification. -/
noncomputable abbrev etaleExtensionByZero {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (A : Type v) [Category.{w} A]
    [∀ F : (smallEtaleSite U)ᵒᵖ ⥤ A, (etaleRestriction f).op.HasLeftKanExtension F]
    [HasWeakSheafify (smallEtaleTopology X) A] :
    Sheaf (smallEtaleTopology U) A ⥤ Sheaf (smallEtaleTopology X) A :=
  Functor.sheafPullbackConstruction.sheafPullback (etaleRestriction f) A
    (smallEtaleTopology U) (smallEtaleTopology X)

/-- Extension by zero for sheaves of abelian groups on small étale sites of algebraic
spaces. -/
noncomputable abbrev abelianExtensionByZero {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] :
    Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1} ⥤
      Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1} :=
  etaleExtensionByZero f AddCommGrpCat.{u + 1}

/-- The opposite restriction functor has genuine pointwise Kan extensions in
the coefficient universe of the small chart categories. -/
instance etaleRestriction_op_hasPointwiseRightKanExtension_addCommGrpCat
    {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    (P : (smallEtaleSite U)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (etaleRestriction f).op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

end AlgebraicGeometry.AlgebraicSpace
