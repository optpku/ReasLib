/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.NodalModel.Power
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

/-!
# Nodal models over discrete valuation rings

This module re-exports étale morphisms and the relative notion of an at-worst-nodal
morphism. It also brings together the affine models defined by `xy = π ^ n` and the
predicate for extensions of discrete valuation rings, given by injective local maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
