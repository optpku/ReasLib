/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint

/-!
# Standard shrinkings of one-step dévissages

This module records standard-open restrictions of one-step dévissages at
ambient points and at points equipped with fibre-support witnesses.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

variable {S : Scheme.{u}} {X : Over S} {ℱ : X.left.Modules}
  [h_lft : LocallyOfFiniteType X.hom] [h_qc : ℱ.IsQuasicoherent]
  [h_ft : ℱ.IsFiniteType] {x : X.left}

/-- A choice of four standard-open neighbourhoods on which a one-step dévissage
at `x` restricts to another one-step dévissage at `x`. -/
structure StandardShrinking (D : OneStepDevissageAtAmbientPoint X ℱ x) where
  /-- The chosen standard open in the base. -/
  base : S.Opens
  /-- The chosen standard open in the source. -/
  source : X.left.Opens
  /-- The chosen standard open in the auxiliary scheme. -/
  auxiliary : D.toOneStepDevissage.Z.left.Opens
  /-- The chosen standard open in the smooth model. -/
  model : D.toOneStepDevissage.Y.left.Opens
  /-- A global section defining the base standard open. -/
  baseSection : Γ(S, ⊤)
  /-- A global section defining the source standard open. -/
  sourceSection : Γ(X.left, ⊤)
  /-- A global section defining the auxiliary standard open. -/
  auxiliarySection : Γ(D.toOneStepDevissage.Z.left, ⊤)
  /-- A global section defining the model standard open. -/
  modelSection : Γ(D.toOneStepDevissage.Y.left, ⊤)
  /-- The base open is the basic open of its chosen section. -/
  base_eq_basicOpen : base = S.basicOpen baseSection
  /-- The source open is the basic open of its chosen section. -/
  source_eq_basicOpen : source = X.left.basicOpen sourceSection
  /-- The auxiliary open is the basic open of its chosen section. -/
  auxiliary_eq_basicOpen :
    auxiliary = D.toOneStepDevissage.Z.left.basicOpen auxiliarySection
  /-- The model open is the basic open of its chosen section. -/
  model_eq_basicOpen : model = D.toOneStepDevissage.Y.left.basicOpen modelSection
  /-- The image of the distinguished source point lies in the base open. -/
  basePoint_mem : X.hom x ∈ base
  /-- The distinguished source point lies in the source open. -/
  sourcePoint_mem : x ∈ source
  /-- The distinguished auxiliary point lies in the auxiliary open. -/
  auxiliaryPoint_mem : D.z ∈ auxiliary
  /-- The distinguished model point lies in the model open. -/
  modelPoint_mem : D.y ∈ model
  /-- The source open maps into the base open. -/
  source_le_base : source ≤ X.hom ⁻¹ᵁ base
  /-- The auxiliary open maps into the base open. -/
  auxiliary_le_base : auxiliary ≤ D.toOneStepDevissage.Z.hom ⁻¹ᵁ base
  /-- The model open maps into the base open. -/
  model_le_base : model ≤ D.toOneStepDevissage.Y.hom ⁻¹ᵁ base
  /-- The auxiliary open maps into the source open under `i`. -/
  auxiliary_le_source : auxiliary ≤ D.toOneStepDevissage.i.left ⁻¹ᵁ source
  /-- The auxiliary open maps into the model open under `π`. -/
  auxiliary_le_model : auxiliary ≤ D.toOneStepDevissage.π.left ⁻¹ᵁ model
  /-- The restricted closed immersion, bundled over the restricted base. -/
  restrictedI :
    Over.mk (D.toOneStepDevissage.Z.hom.resLE base auxiliary auxiliary_le_base) ⟶
      Over.mk (X.hom.resLE base source source_le_base)
  /-- The underlying map of `restrictedI` is the canonical restriction of `i`. -/
  restrictedI_eq :
    restrictedI.left =
      D.toOneStepDevissage.i.left.resLE source auxiliary auxiliary_le_source
  /-- The restricted finite map, bundled over the restricted base. -/
  restrictedPi :
    Over.mk (D.toOneStepDevissage.Z.hom.resLE base auxiliary auxiliary_le_base) ⟶
      Over.mk (D.toOneStepDevissage.Y.hom.resLE base model model_le_base)
  /-- The underlying map of `restrictedPi` is the canonical restriction of `π`. -/
  restrictedPi_eq :
    restrictedPi.left =
      D.toOneStepDevissage.π.left.resLE model auxiliary auxiliary_le_model
  /-- The restricted structure map of the source is locally of finite type. -/
  restrictedLocallyOfFiniteType :
    LocallyOfFiniteType (X.hom.resLE base source source_le_base)
  /-- The restriction of `ℱ` to the source open is quasicoherent. -/
  restrictedQuasicoherent :
    (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
      (Scheme.Opens.instIsOpenImmersionι source)).IsQuasicoherent
  /-- The restriction of `ℱ` to the source open is of finite type. -/
  restrictedFiniteType :
    (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
      (Scheme.Opens.instIsOpenImmersionι source)).IsFiniteType
  /-- The chosen one-step dévissage on the four restricted schemes. -/
  restricted :
    @OneStepDevissageAtAmbientPoint base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ⟨x, sourcePoint_mem⟩
  /-- Its auxiliary scheme is the chosen auxiliary open over the base open. -/
  restricted_Z :
    @OneStepDevissage.Z base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAtAmbientPoint.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted) =
      Over.mk (D.toOneStepDevissage.Z.hom.resLE base auxiliary auxiliary_le_base)
  /-- Its smooth model is the chosen model open over the base open. -/
  restricted_Y :
    @OneStepDevissage.Y base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAtAmbientPoint.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted) =
      Over.mk (D.toOneStepDevissage.Y.hom.resLE base model model_le_base)
  /-- Its closed immersion is the chosen canonical restriction of `i`. -/
  restricted_i :
    HEq (@OneStepDevissage.i base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAtAmbientPoint.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted)) restrictedI
  /-- Its finite map is the chosen canonical restriction of `π`. -/
  restricted_π :
    HEq (@OneStepDevissage.π base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAtAmbientPoint.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted)) restrictedPi
  /-- Its auxiliary module is the restriction of `D.G`. -/
  restricted_G :
    HEq (@OneStepDevissage.G base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAtAmbientPoint.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted))
      (@Scheme.Modules.restrict auxiliary.toScheme D.toOneStepDevissage.Z.left
        D.toOneStepDevissage.G auxiliary.ι
        (Scheme.Opens.instIsOpenImmersionι auxiliary))
  /-- Its distinguished auxiliary point is the restriction of `D.z`. -/
  restricted_z :
    HEq (@OneStepDevissageAtAmbientPoint.z base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ⟨x, sourcePoint_mem⟩ restricted)
      (⟨D.z, auxiliaryPoint_mem⟩ : auxiliary.toScheme)
  /-- Its distinguished model point is the restriction of `D.y`. -/
  restricted_y :
    HEq (@OneStepDevissageAtAmbientPoint.y base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ⟨x, sourcePoint_mem⟩ restricted) (⟨D.y, modelPoint_mem⟩ : model.toScheme)

namespace StandardShrinking

/-- Construct a standard shrinking from four standard opens and an exactly
compatible restricted one-step dévissage. -/
def ofRestriction (D : OneStepDevissageAtAmbientPoint X ℱ x) :=
  @OneStepDevissageAtAmbientPoint.StandardShrinking.mk S X ℱ h_lft h_qc h_ft x D

end StandardShrinking

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAt

variable {S : Scheme.{u}} {X : Over S} {ℱ : X.left.Modules}
  [h_lft : LocallyOfFiniteType X.hom] [h_qc : ℱ.IsQuasicoherent]
  [h_ft : ℱ.IsFiniteType] {x : X.left}

/-- A choice of four standard-open neighbourhoods on which a one-step dévissage
at `x` restricts to another one-step dévissage at `x`. -/
structure StandardShrinking (D : OneStepDevissageAt X ℱ x) where
  /-- The chosen standard open in the base. -/
  base : S.Opens
  /-- The chosen standard open in the source. -/
  source : X.left.Opens
  /-- The chosen standard open in the auxiliary scheme. -/
  auxiliary : D.toOneStepDevissage.Z.left.Opens
  /-- The chosen standard open in the smooth model. -/
  model : D.toOneStepDevissage.Y.left.Opens
  /-- A global section defining the base standard open. -/
  baseSection : Γ(S, ⊤)
  /-- A global section defining the source standard open. -/
  sourceSection : Γ(X.left, ⊤)
  /-- A global section defining the auxiliary standard open. -/
  auxiliarySection : Γ(D.toOneStepDevissage.Z.left, ⊤)
  /-- A global section defining the model standard open. -/
  modelSection : Γ(D.toOneStepDevissage.Y.left, ⊤)
  /-- The base open is the basic open of its chosen section. -/
  base_eq_basicOpen : base = S.basicOpen baseSection
  /-- The source open is the basic open of its chosen section. -/
  source_eq_basicOpen : source = X.left.basicOpen sourceSection
  /-- The auxiliary open is the basic open of its chosen section. -/
  auxiliary_eq_basicOpen :
    auxiliary = D.toOneStepDevissage.Z.left.basicOpen auxiliarySection
  /-- The model open is the basic open of its chosen section. -/
  model_eq_basicOpen : model = D.toOneStepDevissage.Y.left.basicOpen modelSection
  /-- The image of the distinguished source point lies in the base open. -/
  basePoint_mem : X.hom x ∈ base
  /-- The distinguished source point lies in the source open. -/
  sourcePoint_mem : x ∈ source
  /-- The distinguished auxiliary point lies in the auxiliary open. -/
  auxiliaryPoint_mem : D.z ∈ auxiliary
  /-- The distinguished model point lies in the model open. -/
  modelPoint_mem : D.y ∈ model
  /-- The source open maps into the base open. -/
  source_le_base : source ≤ X.hom ⁻¹ᵁ base
  /-- The auxiliary open maps into the base open. -/
  auxiliary_le_base : auxiliary ≤ D.toOneStepDevissage.Z.hom ⁻¹ᵁ base
  /-- The model open maps into the base open. -/
  model_le_base : model ≤ D.toOneStepDevissage.Y.hom ⁻¹ᵁ base
  /-- The auxiliary open maps into the source open under `i`. -/
  auxiliary_le_source : auxiliary ≤ D.toOneStepDevissage.i.left ⁻¹ᵁ source
  /-- The auxiliary open maps into the model open under `π`. -/
  auxiliary_le_model : auxiliary ≤ D.toOneStepDevissage.π.left ⁻¹ᵁ model
  /-- The restricted closed immersion, bundled over the restricted base. -/
  restrictedI :
    Over.mk (D.toOneStepDevissage.Z.hom.resLE base auxiliary auxiliary_le_base) ⟶
      Over.mk (X.hom.resLE base source source_le_base)
  /-- The underlying map of `restrictedI` is the canonical restriction of `i`. -/
  restrictedI_eq :
    restrictedI.left =
      D.toOneStepDevissage.i.left.resLE source auxiliary auxiliary_le_source
  /-- The restricted finite map, bundled over the restricted base. -/
  restrictedPi :
    Over.mk (D.toOneStepDevissage.Z.hom.resLE base auxiliary auxiliary_le_base) ⟶
      Over.mk (D.toOneStepDevissage.Y.hom.resLE base model model_le_base)
  /-- The underlying map of `restrictedPi` is the canonical restriction of `π`. -/
  restrictedPi_eq :
    restrictedPi.left =
      D.toOneStepDevissage.π.left.resLE model auxiliary auxiliary_le_model
  /-- The restricted structure map of the source is locally of finite type. -/
  restrictedLocallyOfFiniteType :
    LocallyOfFiniteType (X.hom.resLE base source source_le_base)
  /-- The restriction of `ℱ` to the source open is quasicoherent. -/
  restrictedQuasicoherent :
    (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
      (Scheme.Opens.instIsOpenImmersionι source)).IsQuasicoherent
  /-- The restriction of `ℱ` to the source open is of finite type. -/
  restrictedFiniteType :
    (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
      (Scheme.Opens.instIsOpenImmersionι source)).IsFiniteType
  /-- The chosen one-step dévissage on the four restricted schemes. -/
  restricted :
    @OneStepDevissageAt base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ⟨x, sourcePoint_mem⟩
  /-- Its auxiliary scheme is the chosen auxiliary open over the base open. -/
  restricted_Z :
    @OneStepDevissage.Z base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAt.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted) =
      Over.mk (D.toOneStepDevissage.Z.hom.resLE base auxiliary auxiliary_le_base)
  /-- Its smooth model is the chosen model open over the base open. -/
  restricted_Y :
    @OneStepDevissage.Y base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAt.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted) =
      Over.mk (D.toOneStepDevissage.Y.hom.resLE base model model_le_base)
  /-- Its closed immersion is the chosen canonical restriction of `i`. -/
  restricted_i :
    HEq (@OneStepDevissage.i base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAt.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted)) restrictedI
  /-- Its finite map is the chosen canonical restriction of `π`. -/
  restricted_π :
    HEq (@OneStepDevissage.π base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAt.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted)) restrictedPi
  /-- Its auxiliary module is the restriction of `D.G`. -/
  restricted_G :
    HEq (@OneStepDevissage.G base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ((X.hom.resLE base source source_le_base) ⟨x, sourcePoint_mem⟩)
      (@OneStepDevissageAt.toOneStepDevissage base.toScheme
        (Over.mk (X.hom.resLE base source source_le_base))
        (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
          (Scheme.Opens.instIsOpenImmersionι source))
        restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
        ⟨x, sourcePoint_mem⟩ restricted))
      (@Scheme.Modules.restrict auxiliary.toScheme D.toOneStepDevissage.Z.left
        D.toOneStepDevissage.G auxiliary.ι
        (Scheme.Opens.instIsOpenImmersionι auxiliary))
  /-- Its distinguished auxiliary point is the restriction of `D.z`. -/
  restricted_z :
    HEq (@OneStepDevissageAt.z base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ⟨x, sourcePoint_mem⟩ restricted)
      (⟨D.z, auxiliaryPoint_mem⟩ : auxiliary.toScheme)
  /-- Its distinguished model point is the restriction of `D.y`. -/
  restricted_y :
    HEq (@OneStepDevissageAt.y base.toScheme
      (Over.mk (X.hom.resLE base source source_le_base))
      (@Scheme.Modules.restrict source.toScheme X.left ℱ source.ι
        (Scheme.Opens.instIsOpenImmersionι source))
      restrictedLocallyOfFiniteType restrictedQuasicoherent restrictedFiniteType
      ⟨x, sourcePoint_mem⟩ restricted) (⟨D.y, modelPoint_mem⟩ : model.toScheme)

namespace StandardShrinking

/-- Construct a standard shrinking from four standard opens and an exactly
compatible restricted one-step dévissage. -/
def ofRestriction (D : OneStepDevissageAt X ℱ x) :=
  @OneStepDevissageAt.StandardShrinking.mk S X ℱ h_lft h_qc h_ft x D

end StandardShrinking

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAt
