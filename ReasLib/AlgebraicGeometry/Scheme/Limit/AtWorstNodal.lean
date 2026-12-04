/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Syntomic.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Limit.RelativeDimension.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Unramified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal

/-!
# At-worst-nodal morphisms and inverse limits

This module gathers the base-change theory for directed inverse systems
with affine transition morphisms, along with syntomicity, relative
dimension, and unramifiedness. It also re-exports the at-worst-nodal
condition: the morphism is syntomic of relative dimension one and its
singular subscheme, cut out by the first Fitting ideal of the relative
differentials, is unramified over the base.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}} {i0 : I} {X0 Y0 : Scheme.{u}}
variable [CompactSpace (D.obj i0)] [QuasiSeparatedSpace (D.obj i0)]
variable [CompactSpace X0] [QuasiSeparatedSpace X0]
variable [CompactSpace Y0] [QuasiSeparatedSpace Y0]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange
