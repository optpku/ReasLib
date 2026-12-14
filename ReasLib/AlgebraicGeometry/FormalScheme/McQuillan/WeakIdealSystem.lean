/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Order.Directed
public import ReasLib.RingTheory.Topology.WeakIdealSystem
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Thickening
public import Mathlib.RingTheory.Ideal.Basic
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan.ChosenFppf.Points
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AlgebraicSpaceColimit

/-!
# Fundamental systems of weak ideals of definition

A fundamental system of weak ideals of definition on a McQuillan formal
scheme is a family of weak ideals of definition which, on every formal affine
open, is a neighbourhood basis of `0`. Existence of such a family is equivalent
to `h_X` being a directed colimit of schemes along thickenings.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

namespace AlgebraicGeometry.McQuillan.FormalScheme

end AlgebraicGeometry.McQuillan.FormalScheme
