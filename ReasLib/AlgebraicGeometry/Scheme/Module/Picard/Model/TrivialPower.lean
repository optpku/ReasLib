/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Model.ExactSequence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Power
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.PrimitiveDivisor

/-!
# Trivial tensor powers on models

This module brings together Picard exact sequences and the Picard classes of
tensor powers of invertible sheaves. It also re-exports the special-fibre modules
on component intersections and primitive divisors over a discrete valuation ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
