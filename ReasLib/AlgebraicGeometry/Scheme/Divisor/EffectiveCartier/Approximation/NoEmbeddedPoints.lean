/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Approximation
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints

/-!
# Effective Cartier divisor approximations without embedded points

An effective Cartier divisor approximation of a codimension-one closed subscheme without
embedded points identifies that subscheme as an effective Cartier divisor.
-/

@[expose] public section

open AlgebraicGeometry
open Set TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

namespace EffectiveCartierDivisorApproximation

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end EffectiveCartierDivisorApproximation

namespace NoEmbeddedPoints

variable {X : Scheme.{u}} [IsNoetherian X]

end NoEmbeddedPoints

end AlgebraicGeometry.Scheme.IdealSheafData
