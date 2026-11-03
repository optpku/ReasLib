/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import Mathlib.AlgebraicGeometry.AffineScheme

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
