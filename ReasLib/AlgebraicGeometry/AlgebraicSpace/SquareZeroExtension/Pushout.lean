/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Pushout of identity-base square-zero f⁻¹𝒪_B-algebra extensions along a coefficient map

Coefficient pushout sends 0 ⟶ ℱ ⟶ 𝒪' ⟶ 𝒪_X ⟶ 0 to the extension of 𝒪_X by 𝒢
obtained as the quotient of the fibre product (𝒪_X ⊕ 𝒢) ×_{𝒪_X} 𝒪' by the
antidiagonal of ℱ along φ : ℱ ⟶ 𝒢.
-/

@[expose] public section

-- Transparent constructions refer to private section functions and their proof laws.
-- This export-elaboration option preserves those implementation details as private.
set_option backward.privateInPublic true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open SheafOfModules.RingedSite

open AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} {f : X ⟶ B}

/-- Objectwise identification of a sheaf-level pullback with the pullback of sections. -/
private def pullbackAppIso {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ) :
    (Limits.pullback p q).obj.obj U ≅ Limits.pullback (p.hom.app U) (q.hom.app U) :=
  ((CategoryTheory.evaluation ((smallEtaleSite X)ᵒᵖ) CommRingCat.{u}).obj U).mapIso
      (preservesLimitIso
          (sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u}) (cospan p q) ≪≫
        HasLimit.isoOfNatIso
          (cospanCompIso (sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u}) p q)) ≪≫
    pullbackObjIso p.hom q.hom U

/-- Pairing of compatible sections into a sheaf-level pullback. -/
private def pullbackSectionMk {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ)
    (a : R.obj.obj U) (b : T.obj.obj U) (h : p.hom.app U a = q.hom.app U b) :
    (Limits.pullback p q).obj.obj U :=
  (pullbackAppIso p q U).inv.hom
    ((IsLimit.conePointUniqueUpToIso
        (limit.isLimit (cospan (p.hom.app U) (q.hom.app U)))
        (CommRingCat.pullbackConeIsLimit (p.hom.app U) (q.hom.app U))).inv.hom
      ⟨(a, b), h⟩)

end AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension
