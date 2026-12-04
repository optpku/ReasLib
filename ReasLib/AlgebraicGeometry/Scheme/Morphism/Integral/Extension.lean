/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Integral morphisms, underlying maps, and pullbacks

This module re-exports integral morphisms of schemes and their stability
under base change. It also re-exports properties of the underlying
topological maps, such as surjectivity and dominance, and the construction
of fibre products by gluing from the affine case.

## References

* Robin Hartshorne, *Algebraic Geometry*, Chapter II, Section 3, for the
  fibre-product construction re-exported from Mathlib.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.IsIntegralHom

end AlgebraicGeometry.IsIntegralHom
