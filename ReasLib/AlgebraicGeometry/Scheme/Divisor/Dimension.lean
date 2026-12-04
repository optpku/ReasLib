/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension
public import ReasLib.Topology.Specialization.Dimension.Catenary
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine

/-!
# Dimension theory for divisors

This module re-exports effective Cartier divisors, defined by invertible ideal
sheaves, and prime divisors, whose irreducible closed supports have codimension one.
It also exports relative dimension functions and the resulting delta dimensions of
irreducible closed sets and closed subschemes, together with catenarity for
specialization chains.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.IsLocallyPrincipalClosedSubscheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.IsLocallyPrincipalClosedSubscheme

namespace AlgebraicGeometry.IsEffectiveCartierDivisor

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.IsEffectiveCartierDivisor

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.PrimeDivisor

end AlgebraicGeometry.PrimeDivisor

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
