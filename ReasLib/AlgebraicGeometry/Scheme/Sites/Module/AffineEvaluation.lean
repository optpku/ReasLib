/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

/-- The affine object over a scheme obtained from an algebra and a map from its spectrum. -/
noncomputable def affineObject {A : CommRingCat.{u}}
    (f : Scheme.Spec.obj (op A) ⟶ S) (B : Under A) : Over S :=
  Over.mk (Spec.map B.hom ≫ f)

end SheafOfModules
