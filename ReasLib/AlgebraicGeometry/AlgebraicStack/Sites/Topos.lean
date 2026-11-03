/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek.Basic
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Inclusion

/-!
# Morphisms of topoi induced by the lisse-étale and flat-fppf inclusions

Each inclusion is continuous and cocontinuous, so it determines a morphism of
topoi whose inverse image is restriction. The set-valued and abelian lower
shrieks are the corresponding sheaf pullbacks. The explicit sheafification
and Kan-extension premises express a bounded-site size convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
