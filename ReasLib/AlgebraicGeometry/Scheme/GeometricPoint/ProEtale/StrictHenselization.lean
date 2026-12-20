/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.ProEtale
public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing

/-!
# Strict henselization as a pro-étale neighbourhood

The spectrum of the étale local ring `𝒪_{S, s̄}^{sh}` is an object of the small
pro-étale site, and evaluation of sheaves there recovers the geometric stalk.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {S : Scheme.{u}}

/-- Evaluation of a section of the étale structure sheaf at a pointed étale
neighbourhood of `s`, as a map to the coefficient field. -/
def strictHenselizationEvalApp (s : GeometricPoint S)
    (U : ((toSmallEtalePoint s).fiber.Elements)ᵒᵖ) :
    ((Functor.Elements.π (toSmallEtalePoint s).fiber).op ⋙
      (Scheme.smallEtaleToScheme S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat).obj U ⟶
      RingCat.of s.K :=
  (forget₂ CommRingCat RingCat).map
    (U.unop.2.left.appTop ≫ (Scheme.ΓSpecIso (.of s.K)).hom)

end AlgebraicGeometry.Scheme.GeometricPoint
