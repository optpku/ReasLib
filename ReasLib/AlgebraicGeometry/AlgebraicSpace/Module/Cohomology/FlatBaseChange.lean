/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.AffineBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.OverAffine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.HigherDirectImage

/-! # Flat base change for cohomology of algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits CategoryTheory.Functor
open Opposite TopCat TopologicalSpace

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.RightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for definitional equality of higher direct images.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

/-- Affine comparison `Γ(Spec A, G) ⊗_A B ⟶ Γ(Spec B, s^* G)` for a module on `Spec A`. -/
private def moduleSpec_pullbackExtendScalars {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (G : (Spec (CommRingCat.of A)).Modules) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
      ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj G) ⟶
    (moduleSpecΓFunctor (R := CommRingCat.of B)).obj
      ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj G) :=
  ((tilde.adjunction (R := CommRingCat.of B)).homEquiv _ _)
    ((tilde.ChangeOfRings.Pullback.iso
        (CommRingCat.ofHom (algebraMap A B))).inv.app
        ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj G) ≫
      (Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((tilde.adjunction (R := CommRingCat.of A)).counit.app G))

variable {X' X Y' Y : AlgebraicSpace S}
variable {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

end AlgebraicGeometry.AlgebraicSpace.Modules
