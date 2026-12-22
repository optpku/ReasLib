/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor

/-!
# Affine objects for evaluating module sheaves

Given a morphism from the spectrum of a commutative ring `A` to a scheme
`S`, `SheafOfModules.affineObject` turns an object in the category of
commutative rings under `A` into an affine scheme over `S`. For a ring map
`A ⟶ B`, the structure morphism is the composite
`Spec B ⟶ Spec A ⟶ S`. This construction supplies the objects on which
to evaluate a module sheaf.
-/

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
