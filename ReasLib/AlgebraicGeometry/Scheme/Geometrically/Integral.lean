/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.RingTheory.Algebra.TensorProduct.Reduced

/-!
# Geometrically Integral Affine Schemes Over a Field

This leaf bridges the morphism-level `GeometricallyIntegral` and
`GeometricallyIrreducible` predicates with the ring-level
`Algebra.IsGeometricallyReduced` predicate for an affine scheme over a field.
The mixed presentation is intentional: geometric irreducibility is already
owned by the scheme API, while geometric reducedness has a useful affine ring
criterion.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace GeometricallyIntegral

end GeometricallyIntegral

section

variable {R : Type u} [CommRing R] [Algebra k R]

end

end AlgebraicGeometry.SchemeOverField
