/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.UniverseLift
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Fppf.DerivedUniverseLift
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel

/-!
# Affine restriction and derived sections of fppf modules

Ordinary restriction evaluates sheaf sections and need not preserve epimorphisms.
Its total right-derived functor is constructed on enlarged coefficients using
K-injective replacements. Exact coefficient enlargement first makes this
construction available for modules with smaller section carriers.

Restriction along arbitrary continuous functors of ringed sites is the natural
generalization of the affine inclusion treated here.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.AssociatedModule CategoryTheory
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver
