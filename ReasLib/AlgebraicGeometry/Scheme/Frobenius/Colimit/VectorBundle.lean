/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Frobenius colimits of vector bundles

This module defines the sequential colimit of finite locally free modules under
absolute-Frobenius pullback and its relation to modules over the Frobenius-colimit sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.FrobeniusColimit

/-- A small model of the bundled category of finite locally free `𝒪_S`-modules. -/
def vectorBundles (S : Scheme.{u}) : Cat.{u + 1, u + 1} :=
  Cat.of (AsSmall.{u + 1, u, u + 1} (ObjectProperty.FullSubcategory
    (fun E : S.Modules ↦ Scheme.Modules.IsFiniteLocallyFree E)))

end AlgebraicGeometry.Scheme.FrobeniusColimit
