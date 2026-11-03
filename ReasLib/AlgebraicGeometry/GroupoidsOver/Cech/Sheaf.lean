/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.CategoryTheory.Fibered.Groupoids.RelativeCech.Extended

/-!
# The extended relative Čech complex of an abelian sheaf

Sheafification of `RelativeCech.complex` on the associated `τ`-site, the
coaugmentation `F ⟶ f_{0,*} f_0⁻¹ F` in `Ab(𝒳_τ)`, and the ℕ-indexed
extended complex with `F` in degree 0.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver AlgebraicTopology CategoryTheory Functor
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech

open Cech

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

end CategoryTheory.FiberedCategoryOver.Groupoids.RelativeCech
