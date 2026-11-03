/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Finite projective modules over Artinian local algebras

The covariant pseudofunctor sending an object `A` of an Artinian local algebra
category to the core of finite projective `A`-modules, together with its
Grothendieck construction.
-/

@[expose] public section

open CategoryTheory
open scoped Bicategory

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat.FiniteProjective

end ArtinianLocalAlgCat.FiniteProjective
