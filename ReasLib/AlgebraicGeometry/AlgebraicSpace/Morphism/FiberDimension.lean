/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension

/-!
# Fibre dimensions of morphisms of algebraic spaces

The relative dimension of a morphism of algebraic spaces at a point, and the
dimension of the local ring of its fibre at that point, are étale-local
numeric invariants. They are computed on any étale scheme square through the
point, matching `Scheme.Hom.fiberDimensionAt` and
`ringKrullDim (Scheme.Hom.fiberStalkAt · ·)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
