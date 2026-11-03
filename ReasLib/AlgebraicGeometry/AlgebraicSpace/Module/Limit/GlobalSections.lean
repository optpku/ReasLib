/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.GlobalSections

/-!
# Colimit comparison for global sections of pullback modules

The over-category diagram consists of global sections obtained by
pulling a module back along a diagram of algebraic spaces, together with its
canonical comparison cocone at a cone point. Invertibility of the comparison
holds for directed limits with quasi-compact, quasi-separated stages and affine transitions.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}
variable {C : Type u} [Category.{v} C]
variable (D : C ⥤ AlgebraicSpace S)

section
variable [UnivLE.{v, u + 1}]

end

end AlgebraicGeometry.AlgebraicSpace.Modules
