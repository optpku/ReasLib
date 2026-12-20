/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Affine schemes over a spectrum

For an affine scheme `U` over `Spec A`, `toUnderObj` packages the ring of
global sections of `U` with its structure map from `A`. The map comes from
pullback of global functions along `U ⟶ Spec A` and the identification of
the global functions on `Spec A` with `A`. The object `specId` is `Spec A`
over itself via the identity morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineOver

/-- Global functions of an affine scheme over `Spec A`, with their structure map from `A`. -/
def toUnderObj (A : CommRingCat.{u}) (U : (Spec A).AffineOverᵒᵖ) : Under A :=
  Under.mk ((Scheme.SpecΓIdentity.app A).inv ≫ Scheme.Γ.map (op (obj (unop U)).hom))

/-- The identity morphism of `Spec A`, viewed as an affine scheme over itself. -/
def specId (A : CommRingCat.{u}) : (Spec A).AffineOver :=
  mk (Spec A) (inferInstance : IsAffine (Spec A)) (𝟙 (Spec A))

end AlgebraicGeometry.Scheme.AffineOver
