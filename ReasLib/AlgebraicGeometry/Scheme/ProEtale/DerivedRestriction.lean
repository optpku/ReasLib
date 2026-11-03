/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Identity
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Derived

/-!
# Derived restriction along pro-étale base change

Restriction of derived objects of sheaves of `Λ`-modules is the derived functor
of `modulePullback` along `baseChange`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

variable {Y X : Scheme.{u}}

variable {Λ : Type w} [Ring Λ]
variable [Abelian (Sheaf (topology X) (ModuleCat.{w} Λ))]
variable [Abelian (Sheaf (topology Y) (ModuleCat.{w} Λ))]

section

end

end AlgebraicGeometry.Scheme.ProEt
