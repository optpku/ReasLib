/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Intersection
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Pushforward
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Variety
public import ReasLib.RingTheory.Catenary.Field

/-!
# Imports for the projection formula for cycles

This module collects the theory of proper intersection, the imports for
proper pushforward of cycles, and the theory of flat pullback for cycles of
fixed dimension. It also exports catenarity results and the relative
dimension gap for morphisms of varieties, defined from the difference of
the dimensions of source and target.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {k : Type u} [Field k]
  (X Y : SchemeOverField k) [Variety X] [Variety Y]
  [Scheme.Regular X.left] [Scheme.Regular Y.left]
  (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
  (r s : ℤ)

end AlgebraicGeometry.AlgebraicCycle
