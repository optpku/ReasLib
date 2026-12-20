/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.StandardEtale

/-!
# Standard morphisms of affine schemes

This file packages standard smooth, standard syntomic, and standard étale morphisms as
morphism properties of the category of affine schemes.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineScheme

/-- The morphism property of affine maps whose underlying scheme map is standard smooth. -/
def standardSmooth : MorphismProperty AffineScheme.{u} :=
  fun X Y f ↦
    @StandardSmooth _ _ (forgetToScheme.map f)
      (AlgebraicGeometry.isAffine_affineScheme X)
      (AlgebraicGeometry.isAffine_affineScheme Y)

/-- The morphism property of affine maps whose underlying scheme map is standard syntomic. -/
def standardSyntomic : MorphismProperty AffineScheme.{u} :=
  fun X Y f ↦
    @StandardSyntomic _ _ (forgetToScheme.map f)
      (AlgebraicGeometry.isAffine_affineScheme X)
      (AlgebraicGeometry.isAffine_affineScheme Y)

/-- The morphism property of affine maps whose global-sections algebra is standard étale. -/
def standardEtale : MorphismProperty AffineScheme.{u} :=
  fun _ _ f ↦
    @Algebra.IsStandardEtale
      (Scheme.Γ.obj (Opposite.op (forgetToScheme.obj _)))
      (Scheme.Γ.obj (Opposite.op (forgetToScheme.obj _))) _ _
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (forgetToScheme.map f))).toAlgebra

end AlgebraicGeometry.AffineScheme
