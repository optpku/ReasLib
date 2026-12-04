/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Contraction
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Weight

/-!
# Special-fibre component weights and contractions

This module re-exports the closed-fibre component and exceptional-curve
contraction APIs together with `componentWeight`. The weight of a reduced
irreducible component is the dimension, as measured by `Module.finrank`, of
its algebra of global sections over the residue field of the base discrete
valuation ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsContraction

end AlgebraicGeometry.IsContraction
