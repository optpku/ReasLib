/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation.Descent

/-! # Canonical morphisms to spectra of global sections -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat TopCat AlgebraicGeometry
open TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme over `S` obtained by pulling `Spec Γ(X, 𝒪_X)` back along the unique morphism
`S ⟶ Spec ℤ`. -/
noncomputable def specGammaOver {S : Scheme.{u}} (X : AlgebraicSpace S) : Over S :=
  (Over.pullback (specULiftZIsTerminal.from S)).obj
    (overSpecZ (Spec (globalSectionsRing X)))

/-- `specGammaOver X` is the pullback of `overSpecZ (Spec (globalSectionsRing X))` along
`S ⟶ Spec ℤ`. -/
theorem specGammaOver_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    specGammaOver X =
      (Over.pullback (specULiftZIsTerminal.from S)).obj
        (overSpecZ (Spec (globalSectionsRing X))) :=
  rfl

/-- The algebraic space over `S` representing maps to `Spec Γ(X, 𝒪_X)`. -/
noncomputable def specGamma {S : Scheme.{u}} (X : AlgebraicSpace S) : AlgebraicSpace S :=
  ofOver (specGammaOver X)

/-- `specGamma X` is the representable algebraic space attached to `specGammaOver X`. -/
theorem specGamma_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    specGamma X = ofOver (specGammaOver X) :=
  rfl

/-- The projection from the fibre product `S ×_{Spec ℤ} Spec Γ(X, 𝒪_X)` onto `Spec Γ(X, 𝒪_X)`. -/
noncomputable def specGamma_fst {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (specGammaOver X).left ⟶ Spec (globalSectionsRing X) :=
  pullback.fst (overSpecZ (Spec (globalSectionsRing X))).hom (specULiftZIsTerminal.from S)

/-- `specGamma_fst X` is the first projection of the defining pullback. -/
theorem specGamma_fst_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    specGamma_fst X =
      pullback.fst (overSpecZ (Spec (globalSectionsRing X))).hom
        (specULiftZIsTerminal.from S) :=
  rfl

/-- The scheme morphism from the chosen atlas of `X` to `Spec Γ(X, 𝒪_X)` classified by the
equalizer inclusion `Γ(X, 𝒪_X) ⟶ Γ(U, 𝒪_U)`. -/
noncomputable def atlasToSpec_scheme {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (chosenPresentation X).U.left ⟶ Spec (globalSectionsRing X) :=
  (chosenPresentation X).U.left.toSpecΓ ≫ Spec.map (globalSectionsRing_ι X)

/-- `atlasToSpec_scheme X` is `U.toSpecΓ` followed by `Spec.map` of the equalizer inclusion. -/
theorem atlasToSpec_scheme_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    atlasToSpec_scheme X =
      (chosenPresentation X).U.left.toSpecΓ ≫ Spec.map (globalSectionsRing_ι X) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
