/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction

/-!
# Polynomial resolutions over an algebra

This module re-exports the polynomial resolution construction for commutative `A`-algebras,
viewed as objects of `Under A`. Repeated application of the free-algebra comonad gives
the resolution degrees. Its counit gives the face maps and its comultiplication gives
the degeneracy maps.

## References

* Johan de Jong and the Stacks Project contributors, *The Stacks Project*,
  Simplicial Methods, [Standard resolutions](https://stacks.math.columbia.edu/tag/08N8).
-/

@[expose] public section

open CategoryTheory
open CommRingCat.Under.PolynomialResolution
open CommRingCat.Under.FreeAlgebra
open Under
open scoped Simplicial

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u}) (B : Under A)

end CategoryTheory.CommRingCat.Under.PolynomialResolution
