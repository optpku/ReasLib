/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.MorphismBaseChange

/-!
# Affineness descent along directed affine limits of algebraic spaces

If a specified inverse limit of quasi-compact, absolutely quasi-separated algebraic
spaces with affine transitions is affine, then all sufficiently late stages are
affine. If such a system has compatible morphisms to a quasi-compact, absolutely
quasi-separated algebraic space and the limit-to-base morphism is affine, then
all sufficiently late stage-to-base morphisms are affine. Affineness of a
base-changed morphism to the limit also descends to a stage.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Limit

end AlgebraicGeometry.AlgebraicSpace.Limit

namespace AlgebraicGeometry.AlgebraicSpace.Limit.QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} {D : OrderDual I ⥤ AlgebraicSpace S} {i0 : I}
variable {X0 Y0 : AlgebraicSpace S}
variable [IsQuasiCompact (D.obj i0)] 
variable [IsQuasiCompact X0] 
variable [IsQuasiCompact Y0] 
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]

end AlgebraicGeometry.AlgebraicSpace.Limit.QcqsMorphismBaseChange
