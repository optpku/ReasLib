/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of relative differentials

This file gives the site-generic comparison between inverse image and relative
differentials.  Its input is a continuous functor of sites; the commutative-ring
sheafification adjunction supplies the structure map used by module pullback.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.RelativeDifferentials

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify K CommRingCat.{max u v}]
variable [HasWeakSheafify K AddCommGrpCat.{max u v}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

/-- The section function underlying the pulled universal derivation. -/
noncomputable def comparisonSection (phi : O₁ ⟶ O₂) {U : Cᵒᵖ}
    (x : O₂.obj.obj U) :
    ((SheafOfModules.pushforward
      (InverseImage.structureMap (J := J) (K := K) F O₂)).obj
      (relativeDifferentials
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi))).val.obj U :=
  (relativeDifferential
    ((InverseImage.ringPullback (J := J) (K := K) F).map phi)).d
    (((F.sheafAdjunctionContinuous CommRingCat.{max u v} J K).unit.app O₂).hom.app U x)

/-- The pulled universal differential is additive on sections. -/
theorem comparisonSection_add (phi : O₁ ⟶ O₂) {U : Cᵒᵖ}
    (x y : O₂.obj.obj U) :
    comparisonSection (J := J) (K := K) F phi (x + y) =
      comparisonSection (J := J) (K := K) F phi x +
        comparisonSection (J := J) (K := K) F phi y :=
  SheafOfModules.RelativeDerivation.InverseImage.pushforwardSection_add
    (J := J) (K := K) F phi
      (relativeDifferential
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi)) x y

/-- The pulled universal differential satisfies the Leibniz rule. -/
theorem comparisonSection_mul (phi : O₁ ⟶ O₂) {U : Cᵒᵖ}
    (x y : O₂.obj.obj U) :
    let P := ((SheafOfModules.pushforward
      (InverseImage.structureMap (J := J) (K := K) F O₂)).obj
      (relativeDifferentials
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi))).val.obj U
    letI : Module (O₂.obj.obj U) P := P.isModule
    comparisonSection (J := J) (K := K) F phi (x * y) =
      x • comparisonSection (J := J) (K := K) F phi y +
        y • comparisonSection (J := J) (K := K) F phi x :=
  SheafOfModules.RelativeDerivation.InverseImage.pushforwardSection_mul
    (J := J) (K := K) F phi
      (relativeDifferential
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi)) x y

/-- The pulled universal differential is natural in the site object. -/
theorem comparisonSection_naturality (phi : O₁ ⟶ O₂)
    {U V : Cᵒᵖ} (rho : U ⟶ V) (x : O₂.obj.obj U) :
    comparisonSection (J := J) (K := K) F phi (O₂.obj.map rho x) =
      (((SheafOfModules.pushforward
        (InverseImage.structureMap (J := J) (K := K) F O₂)).obj
        (relativeDifferentials
          ((InverseImage.ringPullback (J := J) (K := K) F).map phi))).val.map rho)
          (comparisonSection (J := J) (K := K) F phi x) :=
  SheafOfModules.RelativeDerivation.InverseImage.pushforwardSection_naturality
    (J := J) (K := K) F phi
      (relativeDifferential
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi)) rho x

/-- The pulled universal differential vanishes on the base ring sheaf. -/
theorem comparisonSection_base (phi : O₁ ⟶ O₂) {U : Cᵒᵖ}
    (x : O₁.obj.obj U) :
    comparisonSection (J := J) (K := K) F phi (phi.hom.app U x) = 0 :=
  SheafOfModules.RelativeDerivation.InverseImage.pushforwardSection_base
    (J := J) (K := K) F phi
      (relativeDifferential
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi)) x

/-- The relative derivation obtained by applying inverse image to the universal
differential. -/
@[stacks 08RR "inverse-image differential derivation",
  stacks 08TQ "inverse-image differential derivation"]
noncomputable def comparisonDerivation (phi : O₁ ⟶ O₂) :
    Der[phi ; (SheafOfModules.pushforward
      (InverseImage.structureMap (J := J) (K := K) F O₂)).obj
      (relativeDifferentials
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi))] :=
  SheafOfModules.RelativeDerivation.InverseImage.pushforward
    (J := J) (K := K) F phi
      (relativeDifferential
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi))

variable [(SheafOfModules.pushforward
  (InverseImage.structureMap (J := J) (K := K) F O₂)).IsRightAdjoint]

/-- The canonical comparison from the inverse image of relative differentials
to the relative differentials of the inverse-image ring map. -/
@[stacks 08RR "inverse-image differential comparison",
  stacks 08TQ "inverse-image differential comparison"]
noncomputable def comparison (phi : O₁ ⟶ O₂) :
    (InverseImage.modulePullback (J := J) (K := K) F O₂).obj
      (relativeDifferentials phi) ⟶
      relativeDifferentials
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi) :=
  (comparisonDerivation (J := J) (K := K) F phi).pullbackDesc

/-- The universal relative derivation followed by the unit of the module
pullback-pushforward adjunction. -/
noncomputable def unitDerivation (phi : O₁ ⟶ O₂) :
    Der[phi ; (SheafOfModules.pushforward
      (InverseImage.structureMap (J := J) (K := K) F O₂)).obj
      ((InverseImage.modulePullback (J := J) (K := K) F O₂).obj
        (relativeDifferentials phi))] :=
  (relativeDifferential phi).postcomp
    ((SheafOfModules.pullbackPushforwardAdjunction
      (InverseImage.structureMap (J := J) (K := K) F O₂)).unit.app
        (relativeDifferentials phi)).val

/-- Transporting the adjunction-unit derivation back along inverse image gives
a derivation of the pulled-back ring map. -/
noncomputable def inverseDerivation (phi : O₁ ⟶ O₂) :
    Der[(InverseImage.ringPullback (J := J) (K := K) F).map phi ;
      (InverseImage.modulePullback (J := J) (K := K) F O₂).obj
        (relativeDifferentials phi)] :=
  (SheafOfModules.RelativeDerivation.InverseImage.equiv
    (J := J) (K := K) F phi).symm
      (unitDerivation (J := J) (K := K) F phi)

/-- The morphism inverse to the canonical inverse-image comparison on relative differentials. -/
@[stacks 08TQ "inverse-image relative-differentials comparison inverse"]
noncomputable def comparisonInv (phi : O₁ ⟶ O₂) :
    relativeDifferentials
        ((InverseImage.ringPullback (J := J) (K := K) F).map phi) ⟶
      (InverseImage.modulePullback (J := J) (K := K) F O₂).obj
        (relativeDifferentials phi) :=
  relativeDifferentialDesc
    ((InverseImage.ringPullback (J := J) (K := K) F).map phi)
    (inverseDerivation (J := J) (K := K) F phi)

end SheafOfModules.RingedSite.RelativeDifferentials
