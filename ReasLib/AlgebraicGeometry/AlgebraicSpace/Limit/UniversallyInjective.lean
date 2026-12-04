/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Universal injectivity and inverse limits of algebraic spaces

This module brings together base change from a fixed stage of a directed inverse
system with affine transition maps and the theory of universally injective
morphisms. It also exports finite type morphisms and results relating absolute
and relative separation properties.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Limit.QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} {D : OrderDual I ⥤ AlgebraicSpace S} {i0 : I}
variable {X0 Y0 : AlgebraicSpace S}
variable [IsQuasiCompact (D.obj i0)] 
variable [IsQuasiCompact X0] 
variable [IsQuasiCompact Y0] 
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]

end AlgebraicGeometry.AlgebraicSpace.Limit.QcqsMorphismBaseChange
