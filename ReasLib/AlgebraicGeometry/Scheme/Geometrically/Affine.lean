/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine Geometric Properties Over a Field

This leaf is the shared affine bridge between scheme-theoretic geometric
properties and the usual ring presentations after a field base change.  All
three bridges use the same `Spec.map` owner and the same tensor orientation,
so downstream arguments can move between geometric and ring language without
reconstructing a pullback isomorphism or introducing a chapter-local theorem.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SchemeOverField

section

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

end

end AlgebraicGeometry.SchemeOverField
