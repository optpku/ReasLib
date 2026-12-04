/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Intersection

/-!
# Special-fibre components for intersection theory

This module re-exports the reduced irreducible components of the closed fibre
of a scheme over a discrete valuation ring. Each component comes with its
inclusion into the total space and its structure morphism to the spectrum of
the residue field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

end AlgebraicGeometry.Scheme.Hom.SpecialFiber
